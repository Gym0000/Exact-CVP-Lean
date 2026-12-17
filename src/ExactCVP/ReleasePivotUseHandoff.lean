import ExactCVP.ReleasePivotUseFull

/-!
# The live breakpoint between completion and physical use
-/

namespace CVPRelease.PivotUse

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
local notation "widthOf" => LinftySVP.Algorithm.bits
local notation "Mem" => LinftySVP.Algorithm.Memory
open Edge (FitsTable TableAt)

open LinftySVP.Layered.Main.Impl.ReduceBasis.Completion (Layout Ports magnitude requiredWidth)
open Pivot (active input pivot readPivot)
open LinftySVP.Algorithm renaming State → RamState, Program → Prog, run → ramRun
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

open Pivot.Scan (Loaded)

variable {W : Window} {P : Prog} {x : RamState} {n p src L : ℕ} {i : Fin n}
    {z : Fin (n-i.val) → ℤ} {l : Layout W (active z)}

/-- The intermediate state is literally the return of the placed scan
and completion. Both spans share the same program and price limit, and
the stored block is identified directly with the readout at the cut. -/
theorem placed_from_source (lay : BlockLayout l p n) (h : Header p i x.mem)
    (load : Loaded l src x.mem) (hz : z ≠ 0)
    (wide : requiredWidth (n-i.val) (magnitude z) ≤ (W.env 0).width)
    (live : x.halted = false) (here : At P x.pc (fragment ctl (lowered sourceText) x.pc))
    (room : x.pc + (lowered sourceText).size ≤ L) :
    ∃ y u k j,
      y.pc = x.pc + (lowered Pivot.Scan.program).size ∧ y.halted = false ∧
      Span W L P x y k ∧ k ≤ scanTicks z ∧
      WritePrefix P x k (Pivot.Scan.footprint l.vec l.mat (active z)) ∧
      SameOutside (Pivot.Scan.footprint l.vec l.mat (active z)) x.mem y.mem ∧
      Ports l (input z) y.mem ∧ Stored y.mem l.mat (C5.completion (input z)) ∧
      readPivot (n-i.val) y.mem = pivot z ∧
      Returned W P y u blockText j (blockTicks n) (area p n n) (Materialized l p) ∧
      Stored u.mem p (FlagStep.block i (readPivot (n-i.val) y.mem)) ∧
      Span W L P x u (k+j) ∧
      WritePrefix P x (k+j) (Pivot.Scan.footprint l.vec l.mat (active z) ∪ area p n n) ∧
      u.time ≤ x.time + W.unit L * (scanTicks z + blockTicks n) := by
  change At P x.pc (fragment ctl (.seq (lowered Pivot.Scan.program) (lowered blockText)) x.pc) at here
  change x.pc + ((lowered Pivot.Scan.program).size + (lowered blockText).size) ≤ L at room
  obtain ⟨y,k,pc,next,first,fee,_,pre,fr,_,port,st⟩ :=
    Pivot.placed_from_source load wide P x rfl live here.first L (by omega)
  have secondAt : At P y.pc (fragment ctl (lowered blockText) y.pc) := pc ▸ here.second
  obtain ⟨u,j,out⟩ := block_placed lay (h.after_scan (l := l) fr) port st hz
    ((scan_width z).trans wide) next secondAt
  have path := first.join (out.placed.span L (by omega))
  have decode := Pivot.readPivot_eq port st
  exact ⟨y,u,k,j,pc,next,first,fee,pre,fr,port,st,decode,out,
    by rw [decode]; exact out.placed.result.stored,path,
    writePrefix_append first.run (writePrefix_mono pre Finset.subset_union_left)
      (writePrefix_mono out.placed.targets Finset.subset_union_right),
    path.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add fee out.bound)) _)⟩

#print axioms placed_from_source
end CVPRelease.PivotUse
