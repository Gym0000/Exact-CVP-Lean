import ExactCVP.ReleaseTileCountModel

/-!
# One fixed, returning program for all group sizes

20 holds one after exponentiation, 21 holds T, 22 holds T-1, and 23
holds the rounded third dimension. Registers 24, 25 and 26 are the
read cursor, remaining group count and running sum. Registers 27 and
28 first hold the two raw counts and then their rounded values.
-/

namespace CVPRelease.TileCount

open CVP.BlockSearch BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

/-- Compute the exponent for the power routine in register 20. -/
def exponentOps : Ops :=
  [.const r[22] 10, .ediv r[20] r[200] r[22]]

def prepareOps : Ops :=
  [.const r[20] 1, .sub r[22] r[21] r[20],
   .add r[23] r[204] r[22], .ediv r[23] r[23] r[21],
   .mul r[24] r[207] r[20], .mul r[25] r[208] r[20], .const r[26] 0]

def fetchOps : Ops :=
  [.load r[27] r[24], .add r[24] r[24] r[20],
   .load r[28] r[24], .add r[24] r[24] r[20]]

def roundOps : Ops :=
  [.add r[27] r[27] r[22], .ediv r[27] r[27] r[21],
   .add r[28] r[28] r[22], .ediv r[28] r[28] r[21]]

def accumulateOps : Ops :=
  [.mul r[27] r[27] r[28], .mul r[27] r[27] r[23],
   .add r[26] r[26] r[27], .sub r[25] r[25] r[20]]

def body : Text := .seq (block fetchOps) (.seq (block roundOps) (block accumulateOps))

def scan : Text := .whilePos r[25] body

def compute : Text :=
  .seq (block exponentOps) (.seq Setup.powText (.seq (block prepareOps) scan))

/-- The destination is neither read nor written as an accumulator. -/
def counter : Text := .seq compute (.atom (.store r[206] r[26]))

def program : Text := withCounter counter

theorem counter_clean : coinFree (lowered counter) = true := rfl
theorem program_clean : coinFree (lowered program) = true := withCounter_clean counter_clean

theorem counter_size : (lowered counter).size = 36 := rfl
theorem program_size : (lowered program).size = 89 := rfl

/-- Includes both loop exits, the exponent division, and the final store. -/
def fuel (n g : ℕ) := 2 + (1 + (n / 10 * 6 + 3) + (7 + (g * (12+3) + 3))) + 1

theorem fuel_eq (n g : ℕ) : fuel n g = 6 * (n / 10) + 15*g + 17 := by
  unfold fuel
  omega

theorem fuel_linear (n g : ℕ) : fuel n g ≤ 17 * (n+g+1) := by
  rw [fuel_eq]
  omega

theorem program_linear (n g : ℕ) : ticks n + 1 + fuel n g ≤ 54 * (n+g+1) := by
  rw [ticks_eq, fuel_eq]
  omega

/-- The entire interleaved input, in physical address order. -/
def encodeRows (xs : Rows) : List ℤ :=
  xs.flatMap fun row => [(row.1 : ℤ), (row.2 : ℤ)]

theorem encode_length (xs : Rows) : (encodeRows xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons row xs ih =>
    change (row.1 :: row.2 :: encodeRows xs : List ℤ).length = _
    rw [List.length_cons, List.length_cons, ih, List.length_cons]
    omega

/-- The input interval can be anywhere away from the writes of the two
gates. The output can even overlap the stream, as the store is last. -/
structure Source (w : Window) (b base : ℕ) (xs : Rows) : Prop extends Fields b xs where
  stop : base + 2*xs.length ≤ w.hi
  free : Disjoint writes (rg base (2*xs.length))

/-- Memory facts needed on the successful branch only. -/
structure Stream (w : Window) (b : ℕ) (m : Memory) (p base : ℕ) (xs : Rows) : Prop
    extends Source w b base xs where
  high : 256 < p
  low : p < w.hi
  dest : m 206 = (p : ℤ)
  start : m 207 = (base : ℤ)
  groups : m 208 = (xs.length : ℤ)
  data : WordsAt m base (encodeRows xs)

def footprint (p : ℕ) : Finset ℕ := scratch ∪ {p}

variable {w : Window} {b base p a : ℕ} {m u : Memory} {xs : Rows}

theorem mem_scratch : a ∈ scratch ↔ (20 ≤ a ∧ a < 30) ∨ a = 256 := by
  simp only [scratch, Finset.mem_union, mem_rg, Finset.mem_singleton]

theorem mem_writes :
    a ∈ writes ↔ ((20 ≤ a ∧ a < 30) ∨ a = 256) ∨ a = 210 ∨ a = 211 ∨ a = 212 := by
  simp only [writes, firstWrites, secondWrites, Finset.mem_union, mem_scratch,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem mem_footprint : a ∈ footprint p ↔ ((20 ≤ a ∧ a < 30) ∨ a = 256) ∨ a = p := by
  simp only [footprint, Finset.mem_union, mem_scratch, Finset.mem_singleton]

theorem bank_protected (hp : 256 < p) (lo : 200 ≤ a) (hi : a ≤ 212) :
    a ∉ footprint p := by
  rw [mem_footprint]
  omega

theorem scratch_sub : scratch ⊆ writes :=
  Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left

theorem Source.above (h : Fields b xs) (heap : 256 < base)
    (stop : base + 2*xs.length ≤ w.hi) : Source w b base xs := by
  refine ⟨h, stop, Finset.disjoint_left.mpr ?_⟩
  intro a ha ha'
  rw [mem_writes] at ha
  rw [mem_rg] at ha'
  omega

theorem Source.tail {row : ℕ × ℕ} (h : Source w b base (row :: xs)) :
    Source w b (base+2) xs := by
  have len := h.stop
  rw [List.length_cons] at len
  refine ⟨h.toFields.tail, by omega, h.free.mono_right (rg_subset (by omega) ?_)⟩
  rw [List.length_cons]
  omega

theorem Source.frame (s : Source w b base xs) (data : WordsAt m base (encodeRows xs))
    (fr : SameOutside writes m u) : WordsAt u base (encodeRows xs) :=
  wordsAt_frame data fr (by rw [encode_length]; exact s.free)

theorem Stream.frame (s : Stream w b m p base xs) (fr : SameOutside writes m u) :
    Stream w b u p base xs :=
  ⟨s.toSource, s.high, s.low, (fr _ (by rw [mem_writes]; omega)).trans s.dest,
    (fr _ (by rw [mem_writes]; omega)).trans s.start,
    (fr _ (by rw [mem_writes]; omega)).trans s.groups, s.toSource.frame s.data fr⟩

#print axioms exponentOps
#print axioms prepareOps
#print axioms fetchOps
#print axioms roundOps
#print axioms accumulateOps
#print axioms body
#print axioms scan
#print axioms compute
#print axioms counter
#print axioms program
#print axioms counter_clean
#print axioms program_clean
#print axioms Stream.frame

end CVPRelease.TileCount
