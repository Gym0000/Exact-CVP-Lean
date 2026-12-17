import ExactCVP.ReleaseCorrFuelCode

/-! # Composing the returning calls in a common pricing window -/

namespace CVPRelease.CorrFuel

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add Instr)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {W : Window} {s u : Memory} {m n p d x y b : ℕ} {A : Basis m n} {q : ℚ}

theorem common_traffic (src : 257 < p) (endp : p+2+3*(m*n) ≤ W.hi)
    (budget : m+n+(1+m*n*Grid.entryBits A)+2 ≤ W.width)
    (args : Header m n p s) (data : WordsAt s p (Spec.basisFields A)) :
    GridRAM.Traffic W commonText s (commonTicks m n (Grid.entryBits A)) commonWrites
      (Common A) (reads p A) := by
  have wide : W.width ≤ (W.env 0).width := by simp [Window.env]; omega
  refine direct_tail (product_traffic src endp (by omega) (by omega) args data) (fun _ => rfl) ?_
  intro v _ val
  apply (measure_run r[220] r[221] (by omega) (by decide) (by omega) val
    (common_size A) (by omega)).result
  intro u fr length
  exact ⟨(fr 220 (by decide)).trans val, length⟩

theorem common_run (src : 257 < p) (endp : p+2+3*(m*n) ≤ W.hi)
    (budget : m+n+(1+m*n*Grid.entryBits A)+2 ≤ W.width)
    (args : Header m n p s) (data : WordsAt s p (Spec.basisFields A)) :
    Runs W commonText s (commonTicks m n (Grid.entryBits A)) commonWrites (Common A) :=
  asRuns (common_traffic src endp budget args data)

theorem quotient_run (room : 256 < W.hi) (budget : b+2 ≤ (W.env 0).width)
    (num : s 132 = (x : ℤ)) (den : s 133 = (y : ℤ))
    (wx : x.size ≤ b) (wy : y.size ≤ b) (hy : 0 < y) (val : (x : ℚ) / y = q) :
    Runs W quotientText s (quotientTicks b) quotientWrites
      (fun u => Quotient q u ∧ q.num.natAbs.size ≤ b) := by
  refine (reduce_run room (by omega : b ≤ (W.env 0).width) num den wx wy hy val).seq ?_
  rintro v _ ⟨canon,fit⟩
  apply (measure_run r[224] r[223] room (by decide) (by omega) canon.num fit (by omega)).result
  intro u fr length
  exact ⟨⟨⟨(fr 224 (by decide)).trans canon.num, (fr 225 (by decide)).trans canon.den⟩, length⟩,fit⟩

theorem samples_traffic (src : 257 < p) (endp : p+2+3*(m*n) ≤ W.hi)
    (budget : width m n (Grid.entryBits A) d.size b ≤ W.width)
    (args : Args m n p d x y s) (data : WordsAt s p (Spec.basisFields A))
    (wx : x.size ≤ b) (wy : y.size ≤ b) (hy : 0 < y) (val : (x : ℚ) / y = q) :
    GridRAM.Traffic W samples s (sampleTicks m n (Grid.entryBits A) d.size b) sampleWrites
      (fun u => Measures A d q u ∧ q.num.natAbs.size ≤ b) (reads p A) := by
  unfold width at budget
  have wide : W.width ≤ (W.env 0).width := by simp [Window.env]; omega
  have pre : GridRAM.Traffic W (.seq commonText quotientText) s
      (commonTicks m n (Grid.entryBits A) + quotientTicks b) (commonWrites ∪ quotientWrites)
      (fun u => Common A u ∧ Quotient q u ∧ q.num.natAbs.size ≤ b) (reads p A) := by
    refine direct_tail (common_traffic src endp (by omega) args.toHeader data) (fun _ => rfl) ?_
    intro v fr prod
    have vx := (fr 132 (by rw [mem_common]; omega)).trans args.num
    have vy := (fr 133 (by rw [mem_common]; omega)).trans args.den
    apply (quotient_run (by omega) (by omega : b+2 ≤ (W.env 0).width) vx vy wx wy hy val).result
    intro u keep out
    exact ⟨⟨(keep 220 (by rw [mem_quotient]; omega)).trans prod.product,
      (keep 221 (by rw [mem_quotient]; omega)).trans prod.length⟩, out⟩
  refine direct_tail pre (fun _ => rfl) ?_
  rintro v fr ⟨c,r,fit⟩
  have vd := (fr 131 (by rw [Finset.mem_union, mem_common, mem_quotient]; omega)).trans args.depth
  apply (measure_run r[131] r[222] (by omega) (by decide) (by omega) vd le_rfl (by omega)).result
  intro u keep depth
  exact ⟨⟨⟨(keep 220 (by decide)).trans c.product, (keep 221 (by decide)).trans c.length⟩,
    ⟨⟨(keep 224 (by decide)).trans r.num, (keep 225 (by decide)).trans r.den⟩,
     (keep 223 (by decide)).trans r.length⟩, depth⟩, fit⟩

/-- The budget parameters are for composition only. The RAM gets neither
the denominator product nor any width, gcd or precomputed division. -/
theorem kernel_traffic (src : 257 < p) (endp : p+2+3*(m*n) ≤ W.hi)
    (budget : width m n (Grid.entryBits A) d.size b ≤ W.width)
    (args : Args m n p d x y s) (data : WordsAt s p (Spec.basisFields A))
    (wx : x.size ≤ b) (wy : y.size ≤ b) (hy : 0 < y) (val : (x : ℚ) / y = q) :
    GridRAM.Traffic W text s (ticks m n (Grid.entryBits A) d.size b) writes
      (Result A d q) (reads p A) := by
  refine direct_tail (samples_traffic src endp budget args data wx wy hy val) (fun _ => rfl) ?_
  rintro u _ ⟨h,fit⟩
  apply finish_run (by omega) h
  have := common_size A
  have : W.width ≤ (W.env 0).width := by simp [Window.env]; omega
  unfold width at budget
  omega

theorem kernel_run (src : 257 < p) (endp : p+2+3*(m*n) ≤ W.hi)
    (budget : width m n (Grid.entryBits A) d.size b ≤ W.width)
    (args : Args m n p d x y s) (data : WordsAt s p (Spec.basisFields A))
    (wx : x.size ≤ b) (wy : y.size ≤ b) (hy : 0 < y) (val : (x : ℚ) / y = q) :
    Runs W text s (ticks m n (Grid.entryBits A) d.size b) writes (Result A d q) :=
  asRuns (kernel_traffic src endp budget args data wx wy hy val)

def window (m n g p e b : ℕ) : Window :=
  DenomRAM.window (p+2+3*(m*n)) (width m n g e b)

/-- Intrinsic standalone call. A zero numerator is also supported. -/
theorem runs (src : 257 < p) (args : Args m n p d x y s)
    (data : WordsAt s p (Spec.basisFields A)) (hy : 0 < y) (val : (x : ℚ) / y = q) :
    let g := Grid.entryBits A
    let b := x.size + y.size
    Runs (window m n g p d.size b) text s (ticks m n g d.size b) writes (Result A d q) :=
  kernel_run src le_rfl le_rfl args data (Nat.le_add_right ..) (Nat.le_add_left ..) hy val

/-- This is the ABI guarantee used both at return and at every prefix. -/
structure Kept (s u : Memory) : Prop where
  lower : ∀ i, 120 ≤ i → i ≤ 125 → u i = s i
  upper : ∀ i, 127 ≤ i → i ≤ 134 → u i = s i
  high : ∀ i, 257 ≤ i → u i = s i

theorem kept (fr : SameOutside writes s u) : Kept s u := by
  constructor <;> intros <;> apply fr <;> rw [mem_writes] <;> omega

theorem Kept.args (h : Kept s u) (a : Args m n p d x y s) : Args m n p d x y u :=
  ⟨⟨(h.lower 120 le_rfl (by decide)).trans a.rows,
    (h.lower 121 (by decide) (by decide)).trans a.cols,
    (h.upper 130 (by decide) (by decide)).trans a.base⟩,
    (h.upper 131 (by decide) (by decide)).trans a.depth,
    (h.upper 132 (by decide) (by decide)).trans a.num,
    (h.upper 133 (by decide) (by decide)).trans a.den⟩

theorem Kept.words {xs : List ℤ} (h : Kept s u) (src : 257 ≤ p) (data : WordsAt s p xs) :
    WordsAt u p xs := fun i => (h.high _ (by omega)).trans (data i)

#print axioms window
#print axioms kernel_traffic
#print axioms kernel_run
#print axioms runs
#print axioms kept

end CVPRelease.CorrFuel
