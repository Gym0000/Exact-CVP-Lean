import ExactCVP.ReleaseGridFilterPlaced

/-! # Optional direct handoff from the GridRAM return registers -/

namespace CVPRelease.GridFilter

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run run_add instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized)
open Spec (Basis)
open LevelReuse (Cache)
open Grid (Width)
open GridRAM (pack PairAt pairValue)
open ExpLoop (Exact)
open CVPBase (gsLengthSq)

variable {m n a p b d k j r : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {q : Width} {qs : List Width} {u v : Memory}
  {C : Cache n} {W : Window} {s z : State} {P : Program}

/-- The six instructions use the grid generator's rank in 213, grid
base in 212, count in 29 and end in 34. The caller holds the cache
base in 109 and the desired depth in 120. -/
def handoffOps : Ops :=
  [.const r[211] 0, .add r[110] r[212] r[211], .add r[111] r[29] r[211],
   .add r[212] r[34] r[211], .add r[205] r[213] r[211], .add r[210] r[109] r[211]]

def handoffWrites : Finset ℕ := {211,110,111,212,205,210}

def fromGrid : Text := .seq (block handoffOps) text
def gridProgram (pc : ℕ) : Program := fragment ctl (lowered fromGrid) pc

theorem grid_size : (lowered fromGrid).size = 164 := rfl
theorem grid_checked : VarianceRAM.checked (CenterRAM.image fromGrid) = true := by
  change VarianceRAM.checked (fragment ctl (.seq (lowered (block handoffOps)) (lowered text)) 0) = true
  rw [LinftySVP.Algorithm.Structured.fragment_seq]
  exact WindowStep.checked_concat rfl rfl

def gridEnd (A : Basis m n) (p : ℕ) := p + 2*(GridRAM.output A).length

structure Generated (a : ℕ) (C : Cache n) (A : Basis m n) (r p d : ℕ) (u : Memory) : Prop where
  layout : Layout a p (gridEnd A p) n (GridRAM.output A).length
  grid : GridRAM.Result A r p u
  base : u 109 = (a : ℤ)
  resident : Materialized a C u
  depth : u 120 = (d : ℤ)

theorem handoff_exact (h : Generated a C A r p d u) :
    Exact (window a (gridEnd A p) d C (GridRAM.output A)) (block handoffOps)
      u 6 handoffWrites (Input a C p (gridEnd A p) d (GridRAM.output A)) := by
  let W := window a (gridEnd A p) d C (GridRAM.output A)
  have l := tight h.layout C d
  have cap : gridEnd A p + 2*(GridRAM.output A).length ≤ W.hi := l.capacity
  have endp := h.layout.gridEnd
  have cacheEnd := h.layout.cacheEnd
  have top : 256 < W.hi := l.top
  have num : u 29 = ((GridRAM.output A).length : ℤ) := by
    rw [GridRAM.output_length]; exact h.grid.header.length
  have cur : u 34 = (gridEnd A p : ℤ) := h.grid.cursor
  have safe : safeBlock W handoffOps u := by
    have wp := CenterRAM.addrWord (W := W) (show p ≤ W.hi by omega)
    have wa := CenterRAM.addrWord (W := W) (show a ≤ W.hi by omega)
    have wj := CenterRAM.addrWord (W := W) (show (GridRAM.output A).length ≤ W.hi by omega)
    have wb := CenterRAM.addrWord (W := W) (show gridEnd A p ≤ W.hi by omega)
    have wn := CenterRAM.addrWord (W := W) l.rank
    simp [handoffOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, h.grid.args.dest, h.grid.args.cols, h.base, cur, num]
    omega
  have wr : writesIn handoffWrites handoffOps u := by
    simp [handoffOps, writesIn, Named.Op.lower, writeAddress, handoffWrites]
  have f := evalBlock_frame wr
  have preserve (i : ℕ) (hi : 257 ≤ i) : evalBlock handoffOps u i = u i :=
    f _ (by simp [handoffWrites]; omega)
  apply Exact.of_block handoffOps safe wr
  refine ⟨⟨?_, ?_, AdjCheck.of_words h.resident.positive
      (fun i => (preserve _ (h.layout.cacheHigh.trans (Nat.le_add_right ..))).trans
        (h.resident.flat i)),
    fun i => (preserve _ (h.layout.gridHigh.trans (Nat.le_add_right ..))).trans
      (h.grid.table i)⟩, ⟨?_, ?_, (f _ (by decide)).trans h.depth⟩, ?_⟩
  all_goals simp [handoffOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    h.grid.args.cols, h.grid.args.dest, h.base, cur, num]

def gridWrites (A : Basis m n) (p d : ℕ) :=
  handoffWrites ∪ writes (gridEnd A p) (accepted A d (GridRAM.output A)).length

theorem grid_exact (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (h : Generated a (cache D X y) A r p d u) :
    let qs := GridRAM.output A
    let b := gridEnd A p
    Exact (window a b d (cache D X y) qs) fromGrid u (6 + fuel A d qs)
      (gridWrites A p d) (Result a (cache D X y) A p b d qs) := by
  intro qs b
  apply (handoff_exact h).seq (j := fuel A d qs) Finset.subset_union_left Finset.subset_union_right
  intro v _ args
  exact exact_run rep full hn (tight h.layout _ _) (grid_positive A) args

theorem grid_runs (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (h : Generated a (cache D X y) A r p d u) :
    let qs := GridRAM.output A
    let b := gridEnd A p
    Runs (window a b d (cache D X y) qs) fromGrid u (6 + ticks n qs.length)
      (gridWrites A p d) (Result a (cache D X y) A p b d qs) :=
  (grid_exact rep full hn h).runs.mono (Finset.Subset.refl _)
    (Nat.add_le_add_left (fuel_le ..) _) (fun _ _ out => out)

#print axioms handoffOps
#print axioms fromGrid
#print axioms gridProgram
#print axioms handoff_exact
#print axioms grid_runs

end CVPRelease.GridFilter
