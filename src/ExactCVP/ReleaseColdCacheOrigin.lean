import ExactCVP.ReleaseColdCachePlaced

/-!
# Recovering the live arrays at the entry to the outer trials

Follow the actual chain from the two filters to the counter setup, the
old-scale cache construction and the grid input. No old cache entry is
identified with a canonical one.
-/
namespace CVPRelease.ColdCache

open LinftySVP.Algorithm (Memory State Program WellFormed bits run)
open CVP.Parameters (Schedule Cost HasRate Fits hot cold)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open FlagLayout (Bases)
open CanonGate (start)
open CountGate (output)
open GridSwitch (listAt upperBase next)
open RSA.RAM.Lib (WordsAt)
open Edge (TableAt RowAt)

variable {m n g f b : ℕ} {c : Schedule} {A : Basis m n} {t : Fin m → ℚ}
  {x : Tapes n} {us : List (Coeff n)} {a : Bases} {s v : Memory}
  {z y : State} {P : Program}

def matrixBase (A : Basis m n) (x : Tapes n) (a : Bases) :=
  CanonRows.score (start A x a) m n
def targetBase (A : Basis m n) (x : Tapes n) (a : Bases) :=
  CanonRows.target (start A x a) m n
def frontier (c : Schedule) (A : Basis m n) (x : Tapes n) (g : ℕ) :=
  next (replay A x n).basis c (RawCache.dest g m n)

def tracked (j : ℕ) : Prop :=
  j = 105 ∨ 220 ≤ j ∧ j ≤ 224 ∨ j = 231 ∨ 239 ≤ j ∧ j ≤ 255

/-- Two physical arrays and the whole bank of loop parameters. -/
structure Lists (c : Schedule) (A : Basis m n) (b : ℕ) (s : Memory) : Prop where
  counters : GridArgs.Counters c n (GridArgs.height A) s
  coldBase : s 131 = (b : ℤ)
  coldCount : s 132 = ((listAt A (cold c n)).length : ℤ)
  coldWords : WordsAt s b (GridRAM.pack (listAt A (cold c n)))
  hotBase : s 119 = (upperBase A c b : ℤ)
  hotCount : s 115 = ((listAt A (hot c n)).length : ℤ)
  hotWords : WordsAt s (upperBase A c b) (GridRAM.pack (listAt A (hot c n)))

/-- The original grid witness and its frame, together with the raw cache
and the filtered positions that were allocated after it. -/
structure Origin (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (us : List (Coeff n)) (a : Bases) (g : ℕ) (s : Memory) : Prop where
  previous : ∃ r, GridInput.Input c A t x us a g r ∧ FlagBank.Before g r.mem s ∧
    ∀ j, tracked j → s j = r.mem j
  raw : CacheRAM.Materialized (RawCache.base g m n) (FilterWidths.top A t x) s
  lists : Lists c (replay A x n).basis (RawCache.dest g m n) s
  total : us.length = GridArgs.hotCount (replay A x n).basis c

theorem order (c : Schedule) (A : Basis m n) (x : Tapes n) (g : ℕ) :
    g ≤ RawCache.base g m n ∧ RawCache.base g m n ≤ RawCache.dest g m n ∧
    RawCache.dest g m n ≤ frontier c A x g :=
  ⟨Nat.le_add_right .., Nat.le_add_right .., (GridSwitch.nextBound ..).1⟩

theorem grid_high (h : FlagLayout.Layout (cvpBits A t).length m n a) (x : Tapes n) :
    265 ≤ a.cols ∧ a.cols ≤ a.free ∧ a.free ≤ start A x a := by
  have len : 4 ≤ (cvpBits A t).length := by rw [Wire.cvpBits_length]; omega
  have old := h.consumed
  unfold SafeStart.free SafeStart.F₀ SafeStart.a at old
  have first := h.matrix
  have last := h.transformation
  have row := BasisGrid.rowBase_eq a m n
  have stop := BasisGrid.rows_end a m n
  have after : BasisGrid.afterRows a m n ≤ start A x a := BasisGrid.after_le ..
  omega

theorem Origin.high (r : Origin c A t x us a g s) : 265 ≤ g := by
  obtain ⟨_, h, _, _⟩ := r.previous
  obtain ⟨lo, mid, _⟩ := grid_high h.layout x
  exact lo.trans (mid.trans (h.old.trans ((Nat.le_add_right ..).trans h.room)))

/-- In particular the starting frontier is a genuine natural pointer,
not an application of toNat to an unconstrained register. -/
theorem origin (r : Positions.Ready c A t x us z) :
    ∃ a g, Origin c A t x us a g z.mem ∧ z.mem 212 = (frontier c A x g : ℤ) := by
  obtain ⟨u, b, args, ptr, pass⟩ := r.previous
  obtain ⟨a, g, w, v, input, step, phys⟩ := args.previous
  have p := (phys.frame 212 (by decide)).trans step.pointer
  rw [ptr, Int.natCast_inj] at p
  subst b
  obtain ⟨lo, hi, _⟩ := order c A x g
  have high : 258 ≤ g :=
    (show 258 ≤ a.free from ProjectRows.free_high input.layout).trans
      (input.old.trans ((Nat.le_add_right ..).trans input.room))
  have earlier (i : ℕ) (low : 258 ≤ i) (lt : i < RawCache.dest g m n) : z.mem i = v.mem i :=
    (pass.stable _ (.inr (.inr (.inl ⟨by omega, lt⟩)))).trans (phys.unchanged i (by omega))
  have old : FlagBank.Before g w.mem z.mem := fun i hl lt =>
    (earlier _ hl (by omega)).trans (step.old _ hl lt)
  have regs (j : ℕ) (keep : tracked j) : z.mem j = w.mem j := by
    unfold tracked at keep
    exact (pass.stable _ (by omega)).trans
      ((phys.frame _ (by rw [GridArgs.mem_writes]; omega)).trans
        (step.saved _ (by unfold MoveBank.tracked; omega)))
  have raw : CacheRAM.Materialized (RawCache.base g m n) (FilterWidths.top A t x) z.mem :=
    WarmClear.Caches.keep_cache step.cells (fun i hlow lt => earlier i (by omega) lt)
  have total : us.length = GridArgs.hotCount (replay A x n).basis c := by
    apply Int.natCast_inj.mp
    exact input.moveCount.symm.trans ((step.saved 105 (by unfold MoveBank.tracked; decide)).symm.trans
      ((phys.frame 105 (by decide)).symm.trans phys.result.input.total))
  exact ⟨a, g, ⟨⟨w, input, old, regs⟩, raw,
    ⟨pass.counters, pass.coldBase, pass.coldCount, pass.coldWords, pass.hotBase,
      pass.hotCount, pass.hotWords⟩, total⟩, pass.cursor⟩

theorem Lists.read (h : Lists c A b s) :
    Positions.firstList s = GridSolve.positions A (cold c n) ∧
    Positions.secondList s = GridSolve.positions A (hot c n) := by
  rw [Positions.firstList, Positions.secondList, h.coldBase, h.coldCount, h.hotBase, h.hotCount]
  simp only [Int.toNat_natCast]
  exact ⟨GridFilter.read_grid h.coldWords, GridFilter.read_grid h.hotWords⟩

theorem Lists.keep (h : Lists c A b s) (hb : 258 ≤ b)
    (regs : ∀ j, held j → v j = s j) (mem : FlagBank.Before (next A c b) s v) :
    Lists c A b v := by
  have ptr : b + 2*(listAt A (cold c n)).length = upperBase A c b := rfl
  have stop : upperBase A c b + 2*(listAt A (hot c n)).length = next A c b := rfl
  have counters : GridArgs.Counters c n (GridArgs.height A) v := by
    have hh := h.counters
    cases hh
    constructor <;> apply Eq.trans (regs _ (by unfold held; decide)) <;> assumption
  refine ⟨counters, (regs _ (by unfold held; decide)).trans h.coldBase,
    (regs _ (by unfold held; decide)).trans h.coldCount, ?_,
    (regs _ (by unfold held; decide)).trans h.hotBase,
    (regs _ (by unfold held; decide)).trans h.hotCount, ?_⟩
  · intro i
    have := i.isLt.trans_eq (GridRAM.pack_length _)
    exact (mem _ (by omega) (by omega)).trans (h.coldWords i)
  · intro i
    have := i.isLt.trans_eq (GridRAM.pack_length _)
    exact (mem _ (by omega) (by omega)).trans (h.hotWords i)

theorem Origin.keep (h : Origin c A t x us a g s) (regs : ∀ j, held j → v j = s j)
    (mem : FlagBank.Before (frontier c A x g) s v) : Origin c A t x us a g v := by
  have high := h.high
  obtain ⟨lo, hi, bound⟩ := order c A x g
  obtain ⟨r, grid, before, saved⟩ := h.previous
  refine ⟨⟨r, grid, before.seq mem (by omega), fun j hj =>
    (regs j (by unfold tracked at hj; unfold held; omega)).trans (saved j hj)⟩,
    WarmClear.Caches.keep_cache h.raw ?_, h.lists.keep (by omega) regs mem, h.total⟩
  intro i low lt
  change i < RawCache.dest g m n at lt
  exact mem _ (by omega) (by omega)

#print axioms grid_high
#print axioms origin
#print axioms Lists.read
#print axioms Origin.keep
end CVPRelease.ColdCache
