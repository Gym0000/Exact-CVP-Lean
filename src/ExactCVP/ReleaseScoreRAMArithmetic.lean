import ExactCVP.ReleaseEdge

/-! # Signed residuals and magnitude bounds for both partial sums -/

namespace CVPRelease.ScoreRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog loopLog_length)


variable {m n w : ℕ} {X : IntTable m n} {v : Fin m → ℤ} {x z : Fin n → ℤ}

/-- The arithmetic specification. No nonnegativity assumption on any input. -/
noncomputable def dot (x z : Fin n → ℤ) : ℤ := ∑ j, x j * z j

noncomputable def square (X : IntTable m n) (v : Fin m → ℤ) (z : Fin n → ℤ) (i : Fin m) : ℤ :=
  (dot (X i) z - v i) ^ 2

noncomputable def score (X : IntTable m n) (v : Fin m → ℤ) (z : Fin n → ℤ) : ℤ :=
  ∑ i, square X v z i

theorem score_nonneg (X : IntTable m n) (v : Fin m → ℤ) (z : Fin n → ℤ) :
    0 ≤ score X v z := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- At countdown k, exactly the indices in [k,n) have contributed. -/
noncomputable def tailSum (f : Fin n → ℤ) (k : ℕ) : ℤ :=
  ∑ i : Fin n with k ≤ i.val, f i

theorem tail_start (f : Fin n → ℤ) : tailSum f n = 0 := by
  simp [tailSum, Nat.not_le_of_gt (Fin.isLt _)]

theorem tail_end (f : Fin n → ℤ) : tailSum f 0 = ∑ i, f i := by simp [tailSum]

theorem tail_step (f : Fin n → ℤ) (i : Fin n) :
    tailSum f i.val = f i + tailSum f (i.val+1) := by
  let s := Finset.univ.filter fun j : Fin n => i.val+1 ≤ j.val
  have cut : (Finset.univ.filter fun j : Fin n => i.val ≤ j.val) = insert i s := by
    ext j
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  unfold tailSum
  rw [cut, Finset.sum_insert (by simp [s] : i ∉ s)]

theorem tail_bits {f : Fin n → ℤ} (h : Fits w f) (k : ℕ) :
    bits (tailSum f k) ≤ w + n.size := by
  let s := Finset.univ.filter fun i : Fin n => k ≤ i.val
  have card : s.card ≤ n := by simpa using Finset.card_le_univ s
  apply Nat.size_le.mpr
  rw [pow_add]
  calc
    _ ≤ ∑ i ∈ s, (f i).natAbs := Int.natAbs_sum_le s f
    _ ≤ ∑ _i ∈ s, 2^w := Finset.sum_le_sum fun i _ => (Nat.size_le.mp (h i)).le
    _ = 2^w * s.card := by simp [Nat.mul_comm]
    _ < _ := Nat.mul_lt_mul_of_pos_left (card.trans_lt (Nat.lt_size_self _)) (by positivity)

def dotWidth (w n : ℕ) := 2*w + n.size

def scoreWidth (w m n : ℕ) := 2*(dotWidth w n + 1) + m.size

theorem product_bits (hx : Fits w x) (hz : Fits w z) :
    Fits (2*w) (fun i => x i * z i) := by
  intro i
  exact (bits_mul_bound _ _).trans (by have := hx i; have := hz i; omega)

theorem dot_bits (hx : Fits w x) (hz : Fits w z) : bits (dot x z) ≤ dotWidth w n := by
  simpa only [tail_end, dot, dotWidth] using tail_bits (product_bits hx hz) 0

theorem residual_bits (hx : FitsTable w X) (hv : Fits w v) (hz : Fits w z) (i : Fin m) :
    bits (dot (X i) z - v i) ≤ dotWidth w n + 1 :=
  bits_sub_bound _ _ (L := dotWidth w n) (dot_bits (hx i) hz) ((hv i).trans (by unfold dotWidth; omega))

theorem square_bits (hx : FitsTable w X) (hv : Fits w v) (hz : Fits w z) :
    Fits (2*(dotWidth w n + 1)) (square X v z) := by
  intro i
  rw [square, pow_two]
  exact (bits_mul_bound _ _).trans (by have := residual_bits hx hv hz i; omega)

theorem score_bits (hx : FitsTable w X) (hv : Fits w v) (hz : Fits w z) :
    bits (score X v z) ≤ scoreWidth w m n := by
  simpa only [tail_end, score, scoreWidth] using tail_bits (square_bits hx hv hz) 0


#print axioms score
#print axioms score_bits

end CVPRelease.ScoreRAM
