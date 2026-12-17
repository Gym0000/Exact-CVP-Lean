import ExactCVP.ReleaseMoveBank

/-! # Restoring a saved caller and reading the random list in its final memory -/
namespace CVPRelease.MoveBank
open LinftySVP.Algorithm (Program State Memory WellFormed addressBits bits)
open LinftySVP.Algorithm.Structured (At)
open RSA.RAM.Lib (rg)
open RSA.RAM.Lib.Compose (mem_rg)
open CVP.Parameters (Cost Schedule hot)
open Spec (Basis Coeff)
open MatVec (Mat)
open CVPRelease.Flow (Exit)
open FlagImage (Local Stage)
open Spill (Reg)
open MoveReserve (record next slots)
open MoveStream (Label)
open scoped RSA.Machine.Primitives

variable {H S : Program} {s a z : State} {b o m n h u k w g : ℕ} {e : ℤ}
  {X : Mat m n} {A : Basis m n} {τ : Cost} {ρ : ℝ} {c : Schedule}

structure Result (A : Basis m n) (b o k h : ℕ) (s : State) (xs : List (Coeff n)) (z : State) : Prop where
  live : z.halted = false
  well : WellFormed z
  regs : ∀ j, tracked j → z.mem j = s.mem j
  old : ∀ j, 258 ≤ j → j < o → j ≠ b-1 → z.mem j = s.mem j
  length : xs.length = k
  table : Edge.TableAt z.mem o xs.get
  high : ∃ f : ℕ, z.mem 212 = (f:ℤ) ∧ next o k n ≤ f ∧
    f ≤ next o k n + k * MoveOne.increment h A ∧ Guest.Clean f z.mem

theorem restored {y : Exit (List (Label m n h))}
    (input : Input b o u h k w e X s)
    (q : Spill.Return H .save before (record o k n) saved w s a)
    (res : MoveStream.Result H S τ A X e (next o k n) b o h u k a y)
    (site : Guest.Placed H y.state.pc restore) :
    ∃ z, Local H y.state z (fee o k n w) ∧ z.pc = y.state.pc+84 ∧
      Result A b o k h s (y.value.map MoveStream.row) z := by
  have low := input.high
  have prior := input.beforeOutput
  have keep : Spill.Kept (record o k n) saved.length a.mem y.state.mem := by
    intro i hi
    rw [size] at hi
    apply res.stored.kept
    · unfold record; omega
    · unfold next; omega
    · unfold record; omega
    · rw [mem_rg]; unfold record; omega
  obtain ⟨z,sand⟩ := q.around valid.2 res.member keep res.stored.ports.caller.output res.live site
  have last := localRun sand.restore
  have restoreAddr : z.mem 212 = y.state.mem 212 := sand.restore.frame 212
    (by
      rw [Spill.mem_restore]
      rintro (contra | ⟨r,hr,eq⟩)
      · exact (by decide : 212 ≠ (Spill.scratch after).val) contra
      · rw [members,tracked,eq] at hr; omega)
  refine ⟨z,last,sand.restore.next,last.live,last.well res.well,?_,?_,
    by rw [List.length_map,res.length],?_,?_⟩
  · intro j hj
    have small : j < 256 := by unfold tracked at hj;omega
    exact sand.recovered ((members (⟨j,small⟩:Reg)).mpr hj)
  · intro j lo hi different
    have t : j < record o k n := hi.trans_le (Nat.le_add_right ..)
    exact (sand.restore.restore_high (by omega)).trans ((res.stored.kept j lo
      (t.trans_le (Nat.le_add_right ..)) different (by rw [mem_rg];omega)).trans
        (q.outside lo (.inl t)))
  · rw [← res.stored.rows]
    intro i
    have bound : i.val < k := i.isLt.trans_eq (MoveStream.read_length ..)
    rw [List.get_eq_getElem,MoveStream.read_get _ _ _ _ _ bound]
    intro j
    exact sand.restore.restore_high (by omega)
  · refine ⟨_,restoreAddr.trans res.stored.ports.first.base,Nat.le_add_right ..,
      Nat.add_le_add_left res.stored.upper _,?_⟩
    intro j hj
    have bound : o ≤ j := (Nat.le_add_right o (k*n)).trans
      ((Nat.le_add_right _ slots).trans ((Nat.le_add_right ..).trans hj))
    exact (sand.restore.restore_high (by omega)).trans (res.stored.ports.free j hj)

noncomputable def price (S : Program) (τ : Cost) (A : Basis m n) (X : Mat m n)
    (e : ℤ) (o h u k w pc : ℕ) :=
  fee o k n w + (MoveStream.budget S τ A X e (next o k n) h u k (pc+84) + fee o k n w)

theorem execute (hs : Spec.ExactSVP S ρ) (full : LinearIndependent ℚ A.col)
    (pos : 0 < e) (rep : QueryRAM.Represents X e A)
    (input : Input b o u h k w e X s) (grid : u = Moves.gridExponent A)
    (height : h = Moves.height A u) (reps : k = Moves.repetitions h (hot c n) 4)
    (live : s.halted = false) (wf : WellFormed s)
    (here : Guest.Placed H s.pc (program S s.pc)) :
    ∃ μ, Stage H s (price S (Rect.cost hs) A X e o h u k w s.pc)
      (ForestInput.moving A RecPlan.fair (NetCall.service S (Rect.cost hs)) c 4)
      (fun xs z => z.pc = s.pc+(program S s.pc).length ∧ Result A b o k h s xs z) μ := by
  unfold program at here
  obtain ⟨a,q,pc,ent,count⟩ := store input live (Compile.placed_left here)
  have first := localRun q
  have pl := Compile.placed_right here
  rw [save_size,← pc] at pl
  have endAt := Compile.placed_right pl
  have prior := input.low
  have high := input.high
  have en : MoveStream.Entry (next o k n) b o u h k e X a.mem := by
    refine ⟨ent,input.positive,count,input.space,Nat.le_add_right ..,?_,?_⟩
    · apply Finset.disjoint_left.mpr
      intro i h₁ h₂; rw [mem_rg] at h₁ h₂;omega
    · rw [mem_rg];omega
  obtain ⟨μ,run⟩ := MoveStream.physical hs full pos rep en first.live
    (first.well wf) (Compile.placed_left pl)
  have stage : Stage H a (MoveStream.budget S (Rect.cost hs) A X e (next o k n) h u k a.pc)
      (μ.map Exit.value) (fun v state =>
        ∃ y ∈ μ.support, y.value = v ∧ y.state = state) μ :=
    ⟨run.segment,rfl,fun y hy => ⟨⟨y,hy,rfl,rfl⟩,(run.result hy).time⟩⟩
  let post := fun xs z => z.pc = s.pc+(program S s.pc).length ∧ Result A b o k h s xs z
  have back (y) (hy : y ∈ μ.support) (_ : ∃ x ∈ μ.support, x.value = y.value ∧ x.state = y.state) :
      ∃ z, Local H y.state z (fee o k n w) ∧ post (y.value.map MoveStream.row) z := by
    have res := run.result hy
    obtain ⟨z,last,finish,ok⟩ := restored input q res (by rw [res.pc];exact endAt)
    refine ⟨z,last,?_,ok⟩
    rw [finish,res.pc,pc,length,MoveStream.length]
    omega
  obtain ⟨ν,done⟩ := stage.next (List.map MoveStream.row) back
  have law : (μ.map Exit.value).map (List.map MoveStream.row) =
      ForestInput.moving A RecPlan.fair (NetCall.service S (Rect.cost hs)) c 4 := by
    rw [PMF.map_comp,← run.moving grid height reps]
    exact IssuedClip.Flow.map_on (fun y hy => (run.stored hy).rows.symm)
  rw [law,pc] at done
  exact done.before first

#print axioms restored
#print axioms execute
end CVPRelease.MoveBank
