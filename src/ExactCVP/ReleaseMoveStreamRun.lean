import ExactCVP.ReleaseMoveStreamStep

/-! # One initialization and the complete physical traversal -/

namespace CVPRelease.MoveStream

open LinftySVP.Algorithm (Memory Program State WellFormed run run_add addressBits bits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length testState testState_pc)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Spec (Basis Coeff)
open MatVec (Mat)
open CVPRelease.Flow (Exit Segment)
open CVP.Parameters (Cost)

open GDD.Prob (iidList iidList_zero iidList_succ)
variable {pc P Q D b o m n k h u : ℕ} {a t : Memory} {H S : Program} {W : Window}
  {s v w : State} {e : ℤ} {X : Mat m n} {A : Basis m n} {τ : Cost} {ρ : ℝ}
  {ν : PMF (Exit (Coeff n))} {j : Exit (Coeff n)}

variable {μ : PMF (Exit (List (Label m n h)))} {z : Exit (List (Label m n h))}

structure Entry (P b o u h k : ℕ) (e : ℤ) {m n : ℕ} (X : Mat m n) (a : Memory) : Prop where
  one : MoveOne.Entry P b o u h e X a
  positive : 0 < k
  count : a 105 = (k : ℤ)
  scratch : 258 ≤ b-1
  outputEnd : o+k*n ≤ P
  apart : Disjoint (rg b (m*n)) (rg o (k*n))
  away : b-1 ∉ rg o (k*n)

theorem Entry.room (r : Entry P b o u h k e X a) : Room P b o m n k :=
  ⟨r.scratch,r.one.arena.sourceEnd,r.one.arena.outputHigh,r.outputEnd,r.apart,r.away⟩

def initFee (D pc : ℕ) := QueryRAM.charge D (pc+3) 0 3

noncomputable def budget (S : Program) (τ : Cost) (A : Basis m n) (X : Mat m n)
    (e : ℤ) (P h u k pc : ℕ) :=
  let D := cap P k h A
  initFee D pc + k * allowance S τ A X e h u D (pc+3)

theorem linear (pos : 0 < k) :
    budget S τ A X e P h u k pc ≤
      k * (initFee (cap P k h A) pc + allowance S τ A X e h u (cap P k h A) (pc+3)) := by
  rw [budget,Nat.mul_add]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ pos) _

theorem iid_mapM {α : Type} (q : PMF α) (k : ℕ) :
    (List.replicate k ()).mapM (fun _ => q) = iidList q k := by
  induction k with
  | zero => rw [List.replicate_zero,List.mapM_nil,iidList_zero]; rfl
  | succ k ih => rw [List.replicate_succ,List.mapM_cons,ih,iidList_succ]; rfl

/-- All witnesses use the same embedded code, including the restart PC.
The traversal list contains no data, only the proof-side count. -/
structure Run (H S : Program) (τ : Cost) (A : Basis m n) (X : Mat m n) (e : ℤ)
    (P b o h u k : ℕ) (s : State) (μ : PMF (Exit (List (Label m n h)))) : Prop where
  entry : Entry P b o u h k e X s.mem
  well : WellFormed s
  site : At H s.pc (code s.pc S)
  segment : Segment H s (budget S τ A X e P h u k s.pc) μ
  joint : μ.map Exit.value = iidList (trial S τ A h u) k
  path : ∃ v, QueryRAM.Returned (window (cap P k h A)) H s v initText 3 3 (initWrites b) ∧
    v.pc = s.pc+3 ∧ Ports P b o u h k e X v.mem ∧
    ∃ ξ, Traverse.Execution (body H S τ A X e b h u (cap P k h A) (s.pc+3))
      (List.replicate k ()) v ξ ∧ μ = ξ.map (Exit.after 3)

theorem start_ready (ent : Entry P b o u h k e X s.mem)
    (wf : WellFormed s) (init : QueryRAM.Returned (window (cap P k h A)) H s v initText 3 3
      (initWrites b)) (pos : v.pc = s.pc+3) (p : Ports P b o u h k e X v.mem) :
    Ready S A X e b h u (cap P k h A) (s.pc+3) k v := by
  rw [Ready,nextPC,ite_eq_left ent.positive]
  exact ⟨pos,init.live,init.well wf,le_max_right ..,P,o,p,le_max_left ..⟩

/-- Joining the deterministic prefix to an execution preserves *all* labels
and the exact residual-fuel law. -/
theorem assemble (ent : Entry P b o u h k e X s.mem)
    (well : WellFormed s) (site : At H s.pc (code s.pc S))
    (init : QueryRAM.Returned (window (cap P k h A)) H s v initText 3 3 (initWrites b))
    (pos : v.pc = s.pc+3) (p : Ports P b o u h k e X v.mem)
    (exec : Traverse.Execution (body H S τ A X e b h u (cap P k h A) (s.pc+3))
      (List.replicate k ()) v μ) :
    Run H S τ A X e P b o h u k s (μ.map (Exit.after 3)) := by
  refine ⟨ent,well,site,?_,?_,v,init,pos,p,μ,exec,rfl⟩
  · have pre := exec.segment.prepend init.law
    simp only [List.length_replicate,body] at pre
    apply pre.weaken
    unfold budget
    exact Nat.add_le_add_right (show 3 ≤ initFee (cap P k h A) s.pc from Issued.charge_ge ..) _
  · rw [PMF.map_comp]
    have law := exec.law
    simp only [body] at law
    exact law.trans (iid_mapM (trial S τ A h u) k)

/-- An arbitrary placement, with arbitrary live initial clock and peak.
All service and continuation laws are derived at the actual visited states. -/
theorem physical (hs : Spec.ExactSVP S ρ) (full : LinearIndependent ℚ A.col)
    (pos : 0 < e) (rep : QueryRAM.Represents X e A) (ent : Entry P b o u h k e X s.mem)
    (live : s.halted = false) (well : WellFormed s) (site : At H s.pc (code s.pc S)) :
    ∃ μ, Run H S (Rect.cost hs) A X e P b o h u k s μ := by
  obtain ⟨setup,sites⟩ := parts site
  have hi : P ≤ cap P k h A := (Nat.le_add_right ..).trans (le_max_left ..)
  obtain ⟨v,init,pc,p⟩ := start (W := window (cap P k h A)) ent.room ent.one ent.count
    hi (le_max_right ..) live setup
  have ready : (body H S (Rect.cost hs) A X e b h u (cap P k h A) (s.pc+3)).ready
      (List.replicate k ()) v := by
    change Ready _ _ _ _ _ _ _ _ _ (List.replicate k ()).length _
    rw [List.length_replicate]
    exact start_ready ent well init pc p
  obtain ⟨ξ,exec⟩ := Traverse.walk (step hs full pos rep sites) ready
  exact ⟨_,assemble ent well site init pc p exec⟩

theorem Run.visit (g : Run H S τ A X e P b o h u k s μ) (hz : z ∈ μ.support) :
    ∃ v, QueryRAM.Returned (window (cap P k h A)) H s v initText 3 3 (initWrites b) ∧
    v.pc = s.pc+3 ∧ Ports P b o u h k e X v.mem ∧
    ∃ y, Traverse.Path (body H S τ A X e b h u (cap P k h A) (s.pc+3))
      (List.replicate k ()) v y ∧ z = y.after 3 := by
  obtain ⟨v,init,pc,p,ξ,exec,rfl⟩ := g.path
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  exact ⟨v,init,pc,p,y,exec.valid _ hy,rfl⟩

end CVPRelease.MoveStream
