import ExactCVP.ReleaseGridFilterBoundary

/-! # Constructing widths that force both extremal lower cuts -/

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

open ShortRank
open Pick (N count rSq)

theorem positive_encoding (x : ℚ) (hx : 0 < x) :
    ∃ q : Width, (0 < q.1 ∧ 0 < q.2) ∧ GridSolve.decode q = x := by
  refine ⟨(x.num.toNat, x.den), ⟨?_,x.den_pos⟩, ?_⟩
  · have := Rat.num_pos.mpr hx
    change 0 < x.num.toNat
    omega
  · rw [GridSolve.decode_eq]
    exact Pick.nonneg_fraction x hx.le

/-- Compute the comparison bound for the actual chosen candidate.
The witness i is an output of the search, internal to this proof. -/
theorem lower_spec (full : LinearIndependent ℚ A.col) (hn : 0 < n)
    (q : Width) (pos : 0 < GridSolve.decode q) :
    ∃ i ≤ count n, lower A q = (squaredPrefix (Projector.squares A)
      (4 * (GridSolve.decode q * (N n : ℚ)^(24*i) / (N n : ℚ)^8))).val := by
  let x := GridSolve.decode q
  let i := Pick.choose (Projector.squares A) x n
  have eq : rSq x n i = x * (N n : ℚ)^(24*i) / (N n : ℚ)^8 := by
    simp only [rSq, Nat.pow_eq]
    rw [Pick.rescale_eq (show 0 ≤ x from pos.le) _ _ (pow_pos (Pick.N_pos n) 8)]
    simp only [Nat.cast_pow]
  have hs : 0 ≤ rSq x n i := by
    rw [eq]
    exact div_nonneg (mul_nonneg pos.le (by positivity)) (by positivity)
  refine ⟨i, (Pick.choose_min (Projector.squares A) x hn).2.1, ?_⟩
  change (Pick.scan (Projector.squares A) 1 (rSq x n i)).val = _
  rw [Pick.scan_eq_shortPrefix _ _ _ (fun j => (Projector.squares_pos A full j).le) hs,
    shortPrefix, eq]
  norm_num [x]

theorem extreme_widths (full : LinearIndependent ℚ A.col) (hn : 0 < n) :
    ∃ big tiny : Width, (0 < big.1 ∧ 0 < big.2) ∧ (0 < tiny.1 ∧ 0 < tiny.2) ∧
      lower A big = n ∧ lower A tiny = 0 := by
  let z : Fin n := ⟨0,hn⟩
  obtain ⟨i, _, top⟩ := Finset.exists_max_image Finset.univ (Projector.squares A)
    ⟨z, Finset.mem_univ z⟩
  have hN : (1 : ℚ) ≤ N n := by exact_mod_cast Pick.N_pos n
  have hN' : (0 : ℚ) < N n := lt_of_lt_of_le zero_lt_one hN
  have hi := Projector.squares_pos A full i
  have hz := Projector.squares_pos A full z
  let B := (N n : ℚ)^8
  let T := (N n : ℚ)^(24*count n)
  have hb : 1 ≤ B := one_le_pow₀ hN
  have ht : 0 < T := pow_pos hN' _
  have bp : 0 < B := lt_of_lt_of_le zero_lt_one hb
  obtain ⟨big, pb, eb⟩ := positive_encoding (Projector.squares A i * B) (mul_pos hi bp)
  obtain ⟨tiny, pt, et⟩ := positive_encoding (Projector.squares A z / (8*T)) (by positivity)
  refine ⟨big,tiny,pb,pt,?_,?_⟩
  · obtain ⟨j, _, eq⟩ := lower_spec full hn big (positive_decode pb)
    rw [eq, eb, squaredPrefix_eq_iff]
    refine ⟨le_rfl, fun r _ => (top r (Finset.mem_univ r)).trans ?_, fun h => False.elim (by omega)⟩
    change _ ≤ 4 * (Projector.squares A i * B * _ / B)
    rw [mul_right_comm, mul_div_cancel_right₀ _ bp.ne']
    have inc := le_mul_of_one_le_right hi.le (one_le_pow₀ hN (n := 24*j))
    linarith
  · obtain ⟨j, le, eq⟩ := lower_spec full hn tiny (positive_decode pt)
    rw [eq, et, squaredPrefix_eq_iff]
    refine ⟨Nat.zero_le _, fun r h => False.elim (by omega), fun _ => ?_⟩
    change ¬Projector.squares A z ≤ 4 * (Projector.squares A z / (8*T) * _ / B)
    have pow : (N n : ℚ)^(24*j) ≤ T := pow_le_pow_right₀ hN (Nat.mul_le_mul_left _ le)
    have inc := mul_le_mul_of_nonneg_left pow
      (show 0 ≤ Projector.squares A z / (8*T) by positivity)
    have small := div_le_self (show 0 ≤ Projector.squares A z / (8*T) *
      (N n : ℚ)^(24*j) by positivity) hb
    have calcT : Projector.squares A z / (8*T) * T = Projector.squares A z / 8 := by
      field_simp
    linarith

#print axioms lower_spec
#print axioms extreme_widths

end CVPRelease.GridFilter
