import ExactCVP.ReleasePickScanBudget

/-! # Absorbing the common cache denominator into the variance -/

namespace CVPRelease.PickScan

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)


variable {m n i H : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}
variable {D : ℤ}

def scaled (p : Fraction) (D : ℤ) : Fraction := ⟨p.num * D * D, p.den⟩

theorem Represents.scaled (h : Represents p s) (pos : 0 < D) :
    Represents (PickScan.scaled p D) (s * (D : ℚ)^2) := by
  refine ⟨mul_nonneg (mul_nonneg h.num pos.le) pos.le, h.den, ?_⟩
  dsimp only [PickScan.scaled]
  rw [Int.cast_mul, Int.cast_mul, mul_assoc, mul_div_right_comm, h.exactValue, pow_two]

theorem scale_scan (hx : ∀ j, 0 ≤ xs j) (hs : 0 ≤ s) (b : ℕ) {t : ℚ} (ht : 0 < t) :
    Pick.scan (fun j => xs j * t) b (s*t) = Pick.scan xs b s := by
  rw [Pick.scan_eq_shortPrefix _ _ _ (fun j => mul_nonneg (hx j) ht.le)
    (mul_nonneg hs ht.le), Pick.scan_eq_shortPrefix xs b s hx hs]
  apply ShortRank.squaredPrefix_congr
  intro j
  rw [← mul_assoc, mul_le_mul_iff_left₀ ht]

theorem scale_cuts (hx : ∀ j, 0 ≤ xs j) (hs : 0 ≤ s) (n i : ℕ) {t : ℚ} (ht : 0 < t) :
    Pick.lowerCut (fun j => xs j * t) (s*t) n i = Pick.lowerCut xs s n i ∧
    Pick.upperCut (fun j => xs j * t) (s*t) n i = Pick.upperCut xs s n i := by
  have eq (r k : ℕ) (hk : 0 < k) : Pick.rescale (s*t) r k = Pick.rescale s r k * t := by
    rw [Pick.rescale_eq (mul_nonneg hs ht.le) _ _ hk, Pick.rescale_eq hs _ _ hk]
    ring
  have nn (r k : ℕ) (hk : 0 < k) : 0 ≤ Pick.rescale s r k := by
    rw [Pick.rescale_eq hs _ _ hk]
    positivity
  have pos : 0 < Nat.pow (Pick.N n) 8 := pow_pos (Pick.N_pos _) _
  unfold Pick.lowerCut Pick.upperCut Pick.rSq Pick.wSq
  rw [eq _ _ pos, eq _ 1 (by decide)]
  exact ⟨scale_scan hx (nn _ _ pos) _ ht, scale_scan hx (nn _ _ (by decide)) _ ht⟩

theorem scale_pair (l : Layout W d m (pairWidth H))
    (fit : pairBits a (scaled p D) n i ≤ H) (sep : Apart d m pairWrites)
    (hx : ∀ j, Represents (a j) (xs j * (D : ℚ)^2)) (hs : Represents p s)
    (pos : 0 < D) (h : PairInput a d (scaled p D) n i u) :
    Runs W pair u (visitsCost xs s n i) pairWrites
      (fun v => Output xs s n i v ∧ PairInput a d (scaled p D) n i v) := by
  have ht : 0 < (D : ℚ)^2 := by positivity
  have nn (j : Fin m) : 0 ≤ xs j :=
    nonneg_of_mul_nonneg_left (hx j).nonneg ht
  obtain ⟨lo, hi⟩ := scale_cuts nn hs.nonneg n i ht
  have path := pair_run l fit sep hx (hs.scaled pos) h
  unfold visitsCost at path ⊢
  rw [lo, hi] at path
  apply path.result
  rintro v _ ⟨⟨left, right, gap⟩, res⟩
  unfold Pick.gap at gap
  rw [lo] at left
  rw [hi] at right
  rw [lo, hi] at gap
  exact ⟨⟨left, right, gap⟩, res⟩

#print axioms scaled
#print axioms scale_cuts
#print axioms scale_pair

end CVPRelease.PickScan
