import ExactCVP.ReleaseColdCacheRate

/-!
# Local execution from the real post-filter state

The former placement of the movement table, the old raw cache and both
filtered outputs remains available. Registers 226 and 227 select the new
chart. All requests below use the very same replay basis and target.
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

open FlagImage (Local)
open GramScale (columns rhs)

/-- The entry for a trial continuation. The existential exposes the
original flag layout and the two successive cache allocations. -/
structure Ready (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (us : List (Coeff n)) (y : State) : Prop where
  live : y.halted = false
  well : WellFormed y
  arrays : ∃ a g, Origin c A t x us a g y.mem ∧
    let f := frontier c A x g
    y.mem 226 = (f : ℤ) ∧ y.mem 227 = (chart f m n : ℤ) ∧
    y.mem 212 = (finish f m n : ℤ) ∧ Chart f (replay A x n).basis t y.mem
  packed : GramRAM.Packed y.mem (y.mem 226).toNat
    (columns (replay A x n).basis t) (rhs (replay A x n).basis t)
  cache : CacheRAM.Materialized (y.mem 227).toNat (LevelReuse.prepare (replay A x n).basis t) y.mem
  den : y.mem (CacheRAM.denominator (y.mem 227).toNat n) = y.mem 220
  scale : y.mem 220 = (Twice.inputDen (replay A x n).basis t : ℤ)
  clean : Guest.Clean (y.mem 212).toNat y.mem
  bound : (y.mem 212).toNat.size ≤ cursorBound c n (cvpBits A t).length

theorem Ready.header (r : Ready c A t x us y) :
    ∃ a g, Header c A t x us a g y.mem ∧
      Lists c (replay A x n).basis (RawCache.dest g m n) y.mem ∧
      Input (matrixBase A x a) (targetBase A x a) (y.mem 212).toNat
        (replay A x n).basis t y.mem := by
  obtain ⟨a, g, orig, _, _, ptr, _⟩ := r.arrays
  obtain ⟨lo, mid, hi⟩ := order c A x g
  have endp := finish_eq (frontier c A x g) m n
  have clean := r.clean
  rw [ptr, Int.toNat_natCast] at clean ⊢
  exact ⟨a, g, orig.header, orig.lists, orig.header.input (by omega) ptr clean⟩

theorem Ready.locations (r : Ready c A t x us y) :
    let f := (y.mem 226).toNat
    let b := (y.mem 227).toNat
    265 ≤ f ∧ f + (n+1)*m ≤ b ∧ b + CacheRAM.cells n = (y.mem 212).toNat ∧
      (y.mem 221).toNat + m*n = (y.mem 222).toNat ∧
      (y.mem 222).toNat + m = (y.mem 223).toNat ∧
      (y.mem 223).toNat + m = (y.mem 224).toNat ∧
      (y.mem 224).toNat + us.length*n ≤ f := by
  obtain ⟨a, g, orig, col, base, ptr, _⟩ := r.arrays
  have h := orig.header
  obtain ⟨lo, mid, hi⟩ := order c A x g
  have high := orig.high
  have room := h.room
  simp only [col, base, ptr, h.pointers.matrix, h.pointers.rhs, h.pointers.zero, h.pointers.next,
    Int.toNat_natCast]
  exact ⟨by omega, Nat.le_add_right .., rfl, rfl, rfl, rfl, room.trans (by omega)⟩

theorem Ready.lists (r : Ready c A t x us y) :
    Positions.firstList y.mem = GridSolve.positions (replay A x n).basis (cold c n) ∧
    Positions.secondList y.mem = GridSolve.positions (replay A x n).basis (hot c n) := by
  obtain ⟨_, _, orig, _⟩ := r.arrays
  exact orig.lists.read

theorem Ready.samples (r : Ready c A t x us y) :
    GridArgs.Samples (replay A x n).basis c us y.mem ∧
    GridArgs.Counters c n (GridArgs.height (replay A x n).basis) y.mem := by
  obtain ⟨_, _, orig, _⟩ := r.arrays
  exact orig.samples

theorem Ready.turns (r : Ready c A t x us y) (search : Warm.Search n PMF) :
    Positions.actual (replay A x n).basis t y.mem search =
      GridOrder.turns (replay A x n).basis t c us search := by
  obtain ⟨_, _, orig, _⟩ := r.arrays
  exact orig.turns search

theorem Ready.law (r : Ready c A t x us y) (Z : Program) (T : ℕ → ℕ) :
    Positions.walk (replay A x n).basis t y.mem c Z T =
      StreamGate.walk (replay A x n).basis t c Z T us := by
  rw [Positions.walk, r.turns]; rfl

/-- Machine evidence for the entire local prefix, with both rate-zero
budgets evaluated on the original wire. -/
structure Transition (P : Program) (c : Schedule) (A : Basis m n) (t : Fin m → ℚ)
    (x : Tapes n) (us : List (Coeff n)) (z y : State) : Prop where
  physical : ∃ a g, Origin c A t x us a g z.mem ∧
    Execution P z y (matrixBase A x a) (targetBase A x a) (frontier c A x g)
      (width (replay A x n).basis t z.mem) (replay A x n).basis t
  path : Local P z y (price c z.pc n (cvpBits A t).length)
  pc : y.pc = z.pc + 239
  post : Ready c A t x us y
  low : ∀ j, held j → y.mem j = z.mem j
  high : ∀ j, 257 ≤ j → j < (z.mem 212).toNat → y.mem j = z.mem j
  before : y.mem 226 = z.mem 212
  peak : ∀ j ≤ ticks m n, ∀ u ∈ (run P j z).support,
    u.peak ≤ z.peak + spacePrice c z.pc n (cvpBits A t).length
  law : ∀ Z T, Positions.walk (replay A x n).basis t y.mem c Z T =
    Positions.walk (replay A x n).basis t z.mem c Z T

/-- The tape and movement list may be any witnesses in Positions.Ready.
In particular this covers every supported greedy and movement history. -/
theorem from_positions (full : LinearIndependent ℚ A.col) (r : Positions.Ready c A t x us z)
    (site : Guest.Placed P z.pc (program z.pc)) :
    ∃ y, Transition P c A t x us z y := by
  obtain ⟨a, g, orig, h, limit⟩ := entry r
  have ind := (Greedy.replay_represents A x full n).independent
  obtain ⟨y, exec⟩ := placed h ind r.live site
  have out := exec.result
  obtain ⟨charge, cap⟩ := orig.charge full limit z.pc
  have step := exec.local_run charge
  have saved := orig.keep out.low (fun i lo hi => out.high i (by omega) hi)
  obtain ⟨packed, cache, _, den, _, clean⟩ := out.read
  have ready : Ready c A t x us y :=
    ⟨exec.live, step.well r.well, ⟨a, g, saved, out.cols, out.cachePtr, out.cursor, out.toChart⟩,
      packed, cache, den, out.resident.scale, clean, by rw [out.cursor, Int.toNat_natCast]; exact cap⟩
  refine ⟨y, ⟨a, g, orig, exec⟩, step, exec.next, ready, out.low, ?_,
    out.cols.trans h.cursor.symm, ?_, fun Z T => (ready.law Z T).trans (r.law Z T).symm⟩
  · rw [h.cursor, Int.toNat_natCast]; exact out.high
  · intro j hj u hu
    have safe := (prefix_safe exec.toCharged step.time _ hj u hu).2.2.2.1
    rw [TapeRAM.baseline_eq r.well] at safe
    exact safe

theorem local_entry (full : LinearIndependent ℚ A.col) (r : Positions.Ready c A t x us z)
    (site : Guest.Placed P z.pc (program z.pc)) :
    ∃ y, Local P z y (price c z.pc n (cvpBits A t).length) ∧ y.pc = z.pc + 239 ∧
      Ready c A t x us y := by
  obtain ⟨y, h⟩ := from_positions full r site
  exact ⟨y, h.path, h.pc, h.post⟩

#print axioms Ready.header
#print axioms Ready.locations
#print axioms Ready.samples
#print axioms Ready.turns
#print axioms Ready.law
#print axioms from_positions
#print axioms local_entry
end CVPRelease.ColdCache
