import ExactCVP.ReleaseClipRAMBatchRow

/-! # Returning table program for the positional list operation Moves.keep -/

namespace CVPRelease.ClipRAM

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun)

open Chunks (blockLog indirect)
open Edge (Observed Log loopLog)
open ScoreRAM (Traced)

variable {W : Window} {s y : Memory} {p q r m n u w : ℕ} {e : ℤ}
  {A : Spec.Basis m n} {X : IntTable m n} {z : Spec.Coeff n}
variable {l k : ℕ} {Z : IntTable l n}
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.Structured (At fragment SameOutside)

variable {P : Program} {x b : State} {H L : ℕ}

structure Kept (p q r u w : ℕ) (e : ℤ) (A : Spec.Basis m n) (X : IntTable m n) (Z : IntTable l n)
    (s : Memory) : Prop where
  base : BatchBase p q r l u e X s
  init : Initialized q m u e s
  data : TableAt s r (fun i => Moves.clip A u (Z i))
  fits : FitsTable w (fun i => Moves.clip A u (Z i))
  list : List.ofFn (Edge.tableView s r l n) = Moves.keep A u (List.ofFn Z)

theorem Progress.done (h : Progress p q r u e A X Z 0 s) (hz : FitsTable w Z) :
    Kept p q r u w e A X Z s := by
  have out : TableAt s r (fun i => Moves.clip A u (Z i)) := by
    intro i
    simpa using h.data i
  have eq : Edge.tableView s r l n = fun i => Moves.clip A u (Z i) :=
    funext fun i => funext (out i)
  refine ⟨h.base, h.init, out, fun i => fits_clip (hz i) A u, ?_⟩
  rw [eq, Moves.keep, List.map_ofFn]
  rfl

theorem batch_exact (lay : BatchLayout W p q r m n l) (h : BatchInput p q r u e X Z s)
    (scaled : Scaled A X e) (hx : FitsTable w X) (hz : FitsTable w Z) (he : bits e ≤ w)
    (wide : batchWidth w m n u l ≤ (W.env 0).width) :
    ∃ a, Traced W batchText s a (batchTicks A Z u) (batchWrites q r m n l)
      (batchLog p q r u A X Z) ∧ Kept p q r u w e A X Z a := by
  have wl := (max_le_iff.mp wide).2
  obtain ⟨a, setup, init⟩ := setup_exact lay.vHigh lay.vEnd h.base.rows h.base.target
    h.base.scale h.base.exponent he (by unfold batchWidth width at wide; omega)
  obtain ⟨b, start, first⟩ := batch_init A lay (h.setup lay setup.frame) init wl
  have ctrl : ctl ∈ batchWrites q r m n l := by
    rw [mem_batch, show ctl = 256 from rfl]
    omega
  obtain ⟨c, loop, done⟩ := loop_trace (reg := 223) (I := Progress p q r u e A X Z)
    (b := batchBody) (cost := loopTicks A Z u) (f := rowLog p q r u A X Z)
    lay.room ctrl wl rfl (fun _ _ inv => inv.count) (fun _ _ inv => inv.control lay)
    (by
      intro i a inv
      obtain ⟨v, path, next⟩ := batch_step i lay inv scaled hx hz he wide
      refine ⟨v, _, path, next, ?_⟩
      simp only [loopTicks, dite_eq_left i.isLt]) first
  have sub : setupWrites q m ⊆ batchWrites q r m n l :=
    Finset.subset_union_left.trans Finset.subset_union_right
  exact ⟨c, (setup.enlarge sub).seq (start.seq loop), done.done hz⟩

theorem batch_run (lay : BatchLayout W p q r m n l) (h : BatchInput p q r u e X Z s)
    (scaled : Scaled A X e) (hx : FitsTable w X) (hz : FitsTable w Z) (he : bits e ≤ w)
    (wide : batchWidth w m n u l ≤ (W.env 0).width) :
    Runs W batchText s (batchBudget m n u l) (batchWrites q r m n l) (fun y =>
      Kept p q r u w e A X Z y ∧ SameOutside (batchWrites q r m n l) s y ∧
      List.ofFn (Edge.tableView y r l n) = Moves.keep A u (List.ofFn Z)) ∧
    PrefixIn batchText s (batchTicks A Z u) (batchWrites q r m n l) ∧
    Observed batchText s (batchLog p q r u A X Z) := by
  obtain ⟨a, path, result⟩ := batch_exact lay h scaled hx hz he wide
  exact ⟨⟨a, _, path.steps, batch_rate .., ⟨result, path.frame, result.list⟩, path.frame, path.writes⟩,
    path.writes, path.accesses⟩

theorem batch_placed (lay : BatchLayout W p q r m n l) (h : BatchInput p q r u e X Z x.mem)
    (scaled : Scaled A X e) (hx : FitsTable w X) (hz : FitsTable w Z) (he : bits e ≤ w)
    (wide : batchWidth w m n u l ≤ (W.env 0).width)
    (live : x.halted = false) (here : At P x.pc (batchProgram x.pc)) (limit : x.pc+83 ≤ L) :
    ∃ b, Returned W L P x b 83 (batchTicks A Z u) (batchBudget m n u l)
      (batchWrites q r m n l) (batchLog p q r u A X Z) ∧ Kept p q r u w e A X Z b.mem := by
  obtain ⟨_, path, result⟩ := batch_exact lay h scaled hx hz he wide
  exact returned (post := Kept p q r u w e A X Z) path result (batch_rate ..) live here limit

def batchWindow (H w m n u l : ℕ) : Window := ⟨258,H,batchWidth w m n u l,by decide⟩

def batchCharge (H L w m n u l : ℕ) :=
  (1 + 3*(max H L).size + (batchWidth w m n u l + (max H L).size + 3)^2) * batchBudget m n u l

/-- A memory-only table, including repeated vectors and empty rows. -/
theorem keep_placed (lay : BatchLayout (batchWindow H w m n u l) p q r m n l)
    (base : BatchBase p q r l u e X x.mem) (scaled : Scaled A X e)
    (hx : FitsTable w X) (hz : Edge.RegionFits x.mem r (l*n) w) (he : bits e ≤ w)
    (live : x.halted = false) (here : At P x.pc (batchProgram x.pc)) (limit : x.pc+83 ≤ L) :
    let tab := Edge.tableView x.mem r l n
    ∃ b, Returned (batchWindow H w m n u l) L P x b 83 (batchTicks A tab u) (batchBudget m n u l)
        (batchWrites q r m n l) (batchLog p q r u A X tab) ∧
      List.ofFn (Edge.tableView b.mem r l n) = Moves.keep A u (List.ofFn tab) ∧
      b.time ≤ x.time + batchCharge H L w m n u l := by
  have h : BatchInput p q r u e X (Edge.tableView x.mem r l n) x.mem :=
    ⟨base, fun _ _ => rfl⟩
  have wide : batchWidth w m n u l ≤ ((batchWindow H w m n u l).env 0).width := by
    simp only [batchWindow, Window.env]
    omega
  obtain ⟨b, ret, result⟩ := batch_placed lay h scaled hx hz.rows he wide live here limit
  exact ⟨b, ret, result.list, ret.time⟩

#print axioms batch_exact
#print axioms batch_run
#print axioms batch_placed
#print axioms keep_placed
#print axioms Progress.done

end CVPRelease.ClipRAM
