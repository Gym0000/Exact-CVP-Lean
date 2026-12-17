module

public import CVP.MoveGeometry
public import CVP.Sumset
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Differences within one residue class in the two-table search

All energies here are squared Euclidean lengths. For a positive common
energy scale, divide the thresholds D, a and b by that scale first.
The same-code argument estimates the two differences jointly. It needs
only a lower bound for translated endpoints, an upper bound for the sum
of the component energies, and membership of the components in 6V.
-/

@[expose] public section

namespace CVP.SameCode

open Finset CVP.MoveGeometry CVP.Sumset
open scoped Pointwise InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L : AddSubgroup E} {X Y P T : Finset E} {D b a : ℝ} {r n : ℕ}

/-- Squared lengths of the two possible endpoints are bounded from
below even after an arbitrary lattice translation. -/
structure Endpoints (L : AddSubgroup E) (X Y : Finset E) (D b : ℝ) : Prop where
  lower : ∀ x ∈ X, ∀ y ∈ Y, ∀ l ∈ L, D ≤ ‖x + y + l‖ ^ 2 ∧ D ≤ ‖x - y + l‖ ^ 2
  upper : ∀ x ∈ X, ∀ y ∈ Y, ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ D + b
  leftCell : ∀ x ∈ X, Cell L 6 x
  rightCell : ∀ y ∈ Y, Cell L 6 y

def Signed (X : Finset E) (x : E) : Prop := x ∈ X ∨ -x ∈ X

omit [InnerProductSpace ℝ E] in
private theorem signed_neg {x : E} (hx : Signed X x) : Signed X (-x) := by
  simpa only [Signed, neg_neg, or_comm] using hx

private theorem Endpoints.signed_lower (e : Endpoints L X Y D b)
    {x y l : E} (hx : Signed X x) (hy : Signed Y y) (hl : l ∈ L) :
    D ≤ ‖x + y + l‖ ^ 2 := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (e.lower x hx y hy l hl).1
  · simpa only [sub_neg_eq_add] using (e.lower x hx (-y) hy l hl).2
  · have h := (e.lower (-x) hx y hy (-l) (L.neg_mem hl)).2
    rwa [show -x - y + -l = -(x + y + l) by abel, norm_neg] at h
  · have h := (e.lower (-x) hx (-y) hy (-l) (L.neg_mem hl)).1
    rwa [show -x + -y + -l = -(x + y + l) by abel, norm_neg] at h

private theorem Endpoints.signed_upper (e : Endpoints L X Y D b)
    {x y : E} (hx : Signed X x) (hy : Signed Y y) :
    ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ D + b := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    simpa only [norm_neg] using e.upper _ hx _ hy

private theorem Endpoints.cross (e : Endpoints L X Y D b)
    {x y : E} (hx : Signed X x) (hy : Signed Y y) : -2 * ⟪x, y⟫_ℝ ≤ b := by
  have h := e.signed_lower hx hy L.zero_mem
  rw [add_zero, norm_add_sq_real] at h
  linarith only [h, e.signed_upper hx hy]

private theorem Endpoints.direction (e : Endpoints L X Y D b)
    {x y l : E} (hx : Signed X x) (hy : Signed Y y) (hl : l ∈ L) :
    2 * ⟪x + y, l⟫_ℝ ≤ ‖l‖ ^ 2 + 2 * b := by
  have h := e.signed_lower hx hy (L.neg_mem hl)
  rw [← sub_eq_add_neg, norm_sub_sq_real, norm_add_sq_real] at h
  have h' := e.cross hx (signed_neg hy)
  rw [inner_neg_right] at h'
  linarith only [h, h', e.signed_upper hx hy]

/-- A difference of two sums of r signed entries is a sum of 2r signed
entries. Keeping the lattice membership here separates the coset argument
from all estimates with inner products. -/
def Difference (L : AddSubgroup E) (X : Finset E) (r : ℕ) (h : E) : Prop :=
  h ∈ L ∧ ∃ x : Fin (2 * r) → E, (∀ i, Signed X (x i)) ∧ ∑ i, x i = h

private theorem sum_cross (e : Endpoints L X Y D b) {h k : E}
    (hh : Difference L X r h) (hk : Difference L Y r k) :
    -2 * ⟪h, k⟫_ℝ ≤ (2 * (r : ℝ)) * (2 * r * b) := by
  obtain ⟨x, hx, rfl⟩ := hh.2
  obtain ⟨y, hy, rfl⟩ := hk.2
  have row (i : Fin (2 * r)) : -2 * ⟪x i, ∑ j, y j⟫_ℝ ≤ 2 * r * b := by
    have hrow := sum_le_sum (s := univ) (fun j _ => e.cross (hx i) (hy j))
    simpa only [← mul_sum, ← inner_sum, sum_const, card_fin, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat] using hrow
  have htotal := sum_le_sum (s := univ) (fun i _ => row i)
  simpa only [← mul_sum, ← sum_inner, sum_const, card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat] using htotal

private theorem norm_code_vector (e : Endpoints L X Y D b) {h k l : E}
    (hh : Difference L X r h) (hk : Difference L Y r k)
    (hl : l ∈ L) (hc : h + k = ((r : ℝ) + 1) • l) :
    ‖l‖ ^ 2 ≤ 2 * r * b := by
  obtain ⟨x, hx, rfl⟩ := hh.2
  obtain ⟨y, hy, rfl⟩ := hk.2
  have htotal := sum_le_sum (s := univ) (fun i _ => e.direction (hx i) (hy i) hl)
  rw [← mul_sum, ← sum_inner, sum_add_distrib, hc, real_inner_smul_left,
    real_inner_self_eq_norm_sq, sum_const, card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat] at htotal
  linarith only [htotal]

/-- Simultaneous energy estimate for the two differences in either call
to the modular counting argument. The first case costs 60a, the second 52a. -/
theorem difference_energy (e : Endpoints L X Y D b) {h k l : E}
    (hh : Difference L X r h) (hk : Difference L Y r k)
    (hl : l ∈ L) (hc : h + k = ((r : ℝ) + 1) • l)
    (ha : 0 ≤ a) (cases : (r = 1 ∧ b = 5 * a) ∨ (r = 2 ∧ b = a)) :
    ‖h‖ ^ 2 + ‖k‖ ^ 2 ≤ 60 * a := by
  have hcross := sum_cross e hh hk
  have hnorm := norm_code_vector e hh hk hl hc
  have hid := norm_add_sq_real h k
  rw [hc, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow] at hid
  rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num at hcross hnorm hid <;> linarith only [ha, hcross, hnorm, hid]

theorem Difference.cell {h : E} (hh : Difference L X r h)
    (hc : ∀ x ∈ X, Cell L 6 x) (hr : r ≤ 2) : Cell L 24 h := by
  obtain ⟨x, hx, rfl⟩ := hh.2
  intro l hl
  have hi (i : Fin (2 * r)) : 2 * ⟪x i, l⟫_ℝ ≤ 6 * ‖l‖ ^ 2 := by
    rcases hx i with hx | hx
    · exact hc _ hx l hl
    · simpa only [inner_neg_left, inner_neg_right, neg_neg, norm_neg] using
        hc _ hx (-l) (L.neg_mem hl)
  have htotal := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [← mul_sum, ← sum_inner, sum_const, card_fin, nsmul_eq_mul] at htotal
  have hsize : ((2 * r : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show 2 * r ≤ 4 by omega)
  have hmul := mul_le_mul_of_nonneg_right hsize (sq_nonneg ‖l‖)
  linarith only [htotal, hmul]

/-- Representation used by the counting argument for an actual set P. -/
def Differences (L : AddSubgroup E) (X P : Finset E) (r : ℕ) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, Difference L X r (p - q)

variable {t : E}

omit [InnerProductSpace ℝ E] in
private theorem in_lattice (tr : ∀ x ∈ X, x - t ∈ L)
    {x y : E} (hx : x ∈ X) (hy : y ∈ X) : x - y ∈ L := by
  simpa only [sub_sub_sub_cancel_right] using L.sub_mem (tr _ hx) (tr _ hy)

omit [InnerProductSpace ℝ E] in
theorem differences_self (tr : ∀ x ∈ X, x - t ∈ L) : Differences L X X 1 := by
  intro x hx y hy
  refine ⟨in_lattice tr hx hy, ![x, -y], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [Signed, hx, hy]
  · simp [Fin.sum_univ_two, sub_eq_add_neg]

variable [DecidableEq E]

omit [InnerProductSpace ℝ E] in
theorem differences_sum (tr : ∀ x ∈ X, x - t ∈ L) : Differences L X (X + X) 2 := by
  intro p hp q hq
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hp
  obtain ⟨z, hz, w, hw, rfl⟩ := mem_add.mp hq
  refine ⟨?_, ![x, y, -z, -w], ?_, ?_⟩
  · rw [show x + y - (z + w) = x - z + (y - w) by abel]
    exact L.add_mem (in_lattice tr hx hz) (in_lattice tr hy hw)
  · intro i
    fin_cases i <;> simp [Signed, hx, hy, hz, hw]
  · change (∑ i : Fin 4, ![x, y, -z, -w] i) = _
    rw [Fin.sum_univ_four]
    change x + y + -z + -w = _
    abel

omit [InnerProductSpace ℝ E] in
theorem differences_sub (tr : ∀ x ∈ X, x - t ∈ L) : Differences L X (X - X) 2 := by
  intro p hp q hq
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hp
  obtain ⟨z, hz, w, hw, rfl⟩ := mem_sub.mp hq
  refine ⟨L.sub_mem (in_lattice tr hx hy) (in_lattice tr hz hw), ![x, -y, -z, w], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [Signed, hx, hy, hz, hw]
  · change (∑ i : Fin 4, ![x, -y, -z, w] i) = _
    rw [Fin.sum_univ_four]
    change x + -y + -z + w = _
    abel

/-- Choose integer coordinates of each total relative to one fixed total.
Reduction of the coordinates modulo `r + 1` gives the required collision
property even if a generating map has more than one preimage. -/
private theorem residue_encoding (B : (Fin n → ℤ) →+ E) (hB : B.range = L)
    (hp : Differences L X P r) (ht : Differences L Y T r) :
    ∃ code : E × E → Fin n → ZMod (r + 1),
      ∀ p ∈ P ×ˢ T, ∀ q ∈ P ×ˢ T, code p = code q →
        ∃ l ∈ L, (p.1 - q.1) + (p.2 - q.2) = ((r : ℝ) + 1) • l := by
  obtain hempty | ⟨a, ha⟩ := (P ×ˢ T).eq_empty_or_nonempty
  · exact ⟨fun _ _ => 0, by simp [hempty]⟩
  obtain ⟨ha₁, ha₂⟩ := mem_product.mp ha
  have coeff (p : E × E) : ∃ z, p ∈ P ×ˢ T →
      B z = (p.1 - a.1) + (p.2 - a.2) := by
    by_cases h : p ∈ P ×ˢ T
    · obtain ⟨h₁, h₂⟩ := mem_product.mp h
      have hmem := L.add_mem (hp _ h₁ _ ha₁).1 (ht _ h₂ _ ha₂).1
      rw [← hB, AddMonoidHom.mem_range] at hmem
      obtain ⟨z, hz⟩ := hmem
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun hm => (h hm).elim⟩
  choose v hv using coeff
  refine ⟨fun p i => (v p i : ZMod (r + 1)), ?_⟩
  intro p hpm q hqm heq
  have hdiv (i : Fin n) : ∃ z : ℤ, v p i - v q i = ((r + 1 : ℕ) : ℤ) * z :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun heq.symm i)
  choose z hz using hdiv
  have vz : v p - v q = (r + 1) • z := by
    funext i
    rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
    exact hz i
  refine ⟨B z, hB ▸ (show B z ∈ B.range from ⟨z, rfl⟩), ?_⟩
  rw [← Nat.cast_succ, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← vz,
    map_sub, hv _ hpm, hv _ hqm]
  abel

omit [InnerProductSpace ℝ E] [DecidableEq E] in
private theorem label_count {C : Type*} [Fintype C] (A : Finset (E × E))
    (S : Finset E) (code : E × E → C)
    (h : ∀ p ∈ A, ∀ q ∈ A, code p = code q → p.1 - q.1 ∈ S ∧ p.2 - q.2 ∈ S) :
    #A ≤ Fintype.card C * #S ^ 2 := by
  have reps (i : C) : ∃ q : E × E, ∀ p ∈ A, code p = i → q ∈ A ∧ code q = i := by
    by_cases hit : ∃ q ∈ A, code q = i
    · obtain ⟨q, hq⟩ := hit
      exact ⟨q, fun _ _ _ => hq⟩
    · exact ⟨(0, 0), fun p hp eq => (hit ⟨p, hp, eq⟩).elim⟩
  choose f hf using reps
  rw [sq, ← card_product, ← card_univ, ← card_product]
  refine card_le_card_of_injOn (fun p => (code p, p - f (code p))) ?_ ?_
  · intro p hp
    obtain ⟨hq, heq⟩ := hf (code p) p hp rfl
    exact mem_product.mpr ⟨mem_univ _, mem_product.mpr (h p hp _ hq heq.symm)⟩
  · intro p _ q _ eq
    have h₁ : code p = code q := congrArg Prod.fst eq
    have h₂ : p - f (code p) = q - f (code q) := congrArg Prod.snd eq
    rw [h₁] at h₂
    exact sub_left_injective h₂

/-- A finite cover of the relevant short lattice differences. This is the
single short-vector counting input used for all three applications. -/
structure ShortCover (L : AddSubgroup E) (a : ℝ) (F : ℕ) (S : Finset E) : Prop where
  cover : ∀ z ∈ L, Cell L 24 z → ‖z‖ ^ 2 ≤ 60 * a → z ∈ S
  bound : #S ≤ F

variable {F : ℕ} {S : Finset E}

/-- Equation (10) for one or two summands, from the common endpoint
bounds and a cover of short lattice vectors. -/
theorem modular_count (B : (Fin n → ℤ) →+ E) (hB : B.range = L)
    (e : Endpoints L X Y D b) (short : ShortCover L a F S) (ha : 0 ≤ a)
    (cases : (r = 1 ∧ b = 5 * a) ∨ (r = 2 ∧ b = a))
    (hp : Differences L X P r) (ht : Differences L Y T r) :
    #P * #T ≤ (r + 1) ^ n * F ^ 2 := by
  obtain ⟨code, hc⟩ := residue_encoding B hB hp ht
  have hr : r ≤ 2 := by omega
  have collision (p : E × E) (hpm : p ∈ P ×ˢ T) (q : E × E) (hqm : q ∈ P ×ˢ T)
      (heq : code p = code q) : p.1 - q.1 ∈ S ∧ p.2 - q.2 ∈ S := by
    obtain ⟨l, hl, eq⟩ := hc p hpm q hqm heq
    obtain ⟨hx, hy⟩ := mem_product.mp hpm
    obtain ⟨hx', hy'⟩ := mem_product.mp hqm
    have hh := hp _ hx _ hx'
    have hk := ht _ hy _ hy'
    have bound := difference_energy e hh hk hl eq ha cases
    exact ⟨short.cover _ hh.1 (hh.cell e.leftCell hr)
      ((le_add_of_nonneg_right (sq_nonneg _)).trans bound),
      short.cover _ hk.1 (hk.cell e.rightCell hr)
        ((le_add_of_nonneg_left (sq_nonneg _)).trans bound)⟩
  have count := label_count _ _ code collision
  rw [card_product, Fintype.card_fun, Fintype.card_fin, ZMod.card] at count
  exact count.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left short.bound 2))

variable {u v : E}

/-- The mod-two call for the enlarged long table and the short table. -/
theorem one_count (B : (Fin n → ℤ) →+ E) (hB : B.range = L)
    (e : Endpoints L X Y D (5 * a)) (short : ShortCover L a F S) (ha : 0 ≤ a)
    (hx : ∀ x ∈ X, x - u ∈ L) (hy : ∀ y ∈ Y, y - v ∈ L) :
    #X * #Y ≤ 2 ^ n * F ^ 2 :=
  modular_count B hB e short ha (.inl ⟨rfl, rfl⟩) (differences_self hx) (differences_self hy)

/-- The two mod-three calls for the original tables and both signs. -/
theorem two_counts (B : (Fin n → ℤ) →+ E) (hB : B.range = L)
    (e : Endpoints L X Y D a) (short : ShortCover L a F S) (ha : 0 ≤ a)
    (hx : ∀ x ∈ X, x - u ∈ L) (hy : ∀ y ∈ Y, y - v ∈ L) :
    #(X + X) * #(Y + Y) ≤ 3 ^ n * F ^ 2 ∧ #(X - X) * #(Y + Y) ≤ 3 ^ n * F ^ 2 := by
  exact ⟨modular_count B hB e short ha (.inr ⟨rfl, rfl⟩)
      (differences_sum hx) (differences_sum hy),
    modular_count B hB e short ha (.inr ⟨rfl, rfl⟩)
      (differences_sub hx) (differences_sum hy)⟩

/-- The perimeter saving from geometric endpoint bounds. No sumset or
residue-class count is supplied by the caller. -/
theorem dense_perimeter (B : (Fin n → ℤ) →+ E) (hB : B.range = L)
    (e : Endpoints L X Y D a) {d : ℕ} (short : ShortCover L a (2 ^ d) S) (ha : 0 ≤ a)
    (hx : ∀ x ∈ X, x - u ∈ L) (hy : ParityTable L v Y)
    (hd : 750 * d ≤ n) (horder : #Y ≤ #X) (hlarge : 2 ^ n ≤ #X * #Y * 2 ^ d) :
    (#(X + X) + #(X - X)) ^ 25 * 2 ^ (4 * n) ≤ (2 * #X ^ 2) ^ 25 := by
  obtain ⟨hsum, hdiff⟩ := two_counts B hB e short ha hx hy.translated
  have hL : NoTwoTorsion L := by
    intro z _ hz
    have eq : (2 : ℝ) • z = 0 := by
      simpa only [Nat.cast_ofNat] using (Nat.cast_smul_eq_nsmul ℝ 2 z).trans hz
    exact (smul_eq_zero.mp eq).resolve_left (by norm_num)
  exact hy.perimeter hL hd horder hlarge hsum hdiff

section ShortVectors

omit [DecidableEq E]

/-- Two points of 24V cannot differ by a nonzero element of 64L. -/
theorem cell_mod64 {x y l : E} (hx : Cell L 24 x) (hy : Cell L 24 y)
    (hl : l ∈ L) (he : x - y = (64 : ℝ) • l) : x = y := by
  have hneg := hy (-l) (L.neg_mem hl)
  rw [inner_neg_right, norm_neg] at hneg
  have e : ⟪x - y, l⟫_ℝ = ⟪(64 : ℝ) • l, l⟫_ℝ := by rw [he]
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at e
  have zero : ‖l‖ = 0 := by nlinarith only [e, hneg, hx l hl]
  rw [norm_eq_zero.mp zero, smul_zero] at he
  exact sub_eq_zero.mp he

/-- Gaussian with inverse squared width c (including the factor π). -/
noncomputable def weight (c : ℝ) (x : E) : ℝ := Real.exp (-c * ‖x‖ ^ 2)

variable {c : ℝ}

private theorem pair_weight (x y : E) :
    2 * weight c x * weight c y ≤ weight c (x + y) + weight c (x - y) := by
  have prod : weight c (x + y) * weight c (x - y) = (weight c x * weight c y) ^ 2 := by
    unfold weight
    rw [← Real.exp_add, ← Real.exp_add, sq (Real.exp _), ← Real.exp_add, norm_add_sq_real,
      norm_sub_sq_real]
    congr 1
    ring
  apply (sq_le_sq₀ (by unfold weight; positivity) (by unfold weight; positivity)).mp
  rw [mul_assoc, mul_pow, ← prod]
  nlinarith only [sq_nonneg (weight c (x + y) - weight c (x - y))]

private theorem scaled_mem {l : E} (hl : l ∈ L) : (64 : ℝ) • l ∈ L := by
  simpa only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat] using L.nsmul_mem hl 64

private theorem coset_summable (hs : Summable fun l : L => weight c (l : E))
    {x : E} (hx : x ∈ L) :
    Summable fun l : L => weight c (x + (64 : ℝ) • (l : E)) := by
  let f : L → L := fun l => ⟨x + (64 : ℝ) • (l : E), L.add_mem hx (scaled_mem l.2)⟩
  have inj : Function.Injective f := by
    intro p q eq
    have h : x + (64 : ℝ) • (p : E) = x + (64 : ℝ) • (q : E) := congrArg Subtype.val eq
    exact Subtype.ext (smul_right_injective E (by norm_num : (64 : ℝ) ≠ 0) (add_left_cancel h))
  simpa only [Function.comp_def, f] using hs.comp_injective inj

/-- Lower bound for one coset, obtained by pairing opposite shifts in
the absolutely convergent sum. -/
theorem coset_mass_lower (hs : Summable fun l : L => weight c (l : E))
    {x : E} (hx : x ∈ L) :
    weight c x * (∑' l : L, weight c ((64 : ℝ) • (l : E))) ≤
      ∑' l : L, weight c (x + (64 : ℝ) • (l : E)) := by
  have h₀ : Summable (fun l : L => weight c ((64 : ℝ) • (l : E))) := by
    simpa only [zero_add] using coset_summable hs L.zero_mem
  let f (l : L) := weight c (x + (64 : ℝ) • (l : E))
  have hf : Summable f := coset_summable hs hx
  have hg : Summable (fun l : L => f (-l)) := hf.comp_injective (Equiv.neg L).injective
  have p (l : L) : 2 * weight c x * weight c ((64 : ℝ) • (l : E)) ≤ f l + f (-l) := by
    simpa only [f, AddSubgroup.coe_neg, smul_neg, sub_eq_add_neg] using
      pair_weight (c := c) x ((64 : ℝ) • (l : E))
  have h := (h₀.mul_left (2 * weight c x)).tsum_le_tsum p (hf.add hg)
  have swap : (∑' l : L, f (-l)) = ∑' l : L, f l := (Equiv.neg L).tsum_eq f
  rw [h₀.tsum_mul_left, hf.tsum_add hg, swap, mul_assoc, ← two_mul] at h
  exact le_of_mul_le_mul_left h (by norm_num : (0 : ℝ) < 2)

private theorem disjoint_mass (hs : Summable fun l : L => weight c (l : E))
    (hS : ∀ x ∈ S, x ∈ L ∧ Cell L 24 x) :
    (∑ x : S, ∑' l : L, weight c ((x : E) + (64 : ℝ) • (l : E))) ≤
      ∑' l : L, weight c (l : E) := by
  let f (p : S × L) : L := ⟨(p.1 : E) + (64 : ℝ) • (p.2 : E),
    L.add_mem (hS _ p.1.2).1 (scaled_mem p.2.2)⟩
  have inj : Function.Injective f := by
    rintro ⟨x, p⟩ ⟨y, q⟩ he
    have eq : (x : E) + (64 : ℝ) • (p : E) = (y : E) + (64 : ℝ) • (q : E) :=
      congrArg Subtype.val he
    have hd : (x : E) - y = (64 : ℝ) • ((q : E) - p) := by
      rw [smul_sub]
      exact sub_eq_sub_iff_add_eq_add.mpr (eq.trans (add_comm ..))
    have hxy := cell_mod64 (hS _ x.2).2 (hS _ y.2).2 (L.sub_mem q.2 p.2) hd
    rw [hxy] at eq
    exact Prod.ext (Subtype.ext hxy) (Subtype.ext
      (smul_right_injective E (by norm_num : (64 : ℝ) ≠ 0) (add_left_cancel eq)))
  have h := tsum_comp_le_tsum_of_inj hs (fun _ => Real.exp_nonneg _) inj
  rw [(hs.comp_injective inj).tsum_prod, tsum_fintype] at h
  exact h

/-- With `c = π/s²` this is the centered mass at width `s / 2^j`. -/
noncomputable def dyadicMass (L : AddSubgroup E) (c : ℝ) (j : ℕ) : ℝ :=
  ∑' l : L, weight c ((2 : ℝ) ^ j • (l : E))

variable {d : ℕ}

/-- Six consecutive centered-mass bounds, one for each halving of the
width from s down to s/64. -/
def SixBounds (L : AddSubgroup E) (c : ℝ) (d : ℕ) : Prop :=
  ∀ j < 6, dyadicMass L c j ≤ (2 : ℝ) ^ (25 * d) * dyadicMass L c (j + 1)

private theorem total_mass (hg : SixBounds L c d) :
    (∑' l : L, weight c (l : E)) ≤
      (2 : ℝ) ^ (150 * d) * ∑' l : L, weight c ((64 : ℝ) • (l : E)) := by
  have steps (k : ℕ) (hk : k ≤ 6) :
      dyadicMass L c 0 ≤ (2 : ℝ) ^ (25 * d * k) * dyadicMass L c k := by
    induction k with
    | zero => simp
    | succ k ih =>
      apply (ih (by omega)).trans
      rw [Nat.mul_succ, pow_add, mul_assoc ((2 : ℝ) ^ (25 * d * k))]
      exact mul_le_mul_of_nonneg_left (hg k hk) (by positivity : (0 : ℝ) ≤ 2 ^ (25 * d * k))
  have h := steps 6 le_rfl
  rw [show 25 * d * 6 = 150 * d by omega] at h
  simpa only [dyadicMass, pow_zero, one_smul, show (2 : ℝ) ^ 6 = 64 by norm_num] using h

omit [InnerProductSpace ℝ E] in
private theorem short_weight (hc : 0 ≤ c)
    (hscale : c * a ≤ 1500 * d * Real.log 2) {x : E} (hx : ‖x‖ ^ 2 ≤ 60 * a) :
    1 ≤ (2 : ℝ) ^ (90000 * d) * weight c x := by
  have pow : (2 : ℝ) ^ (90000 * d) = Real.exp (((90000 * d : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [weight, pow, ← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp, Nat.cast_mul,
    Nat.cast_ofNat]
  linarith only [hscale, mul_le_mul_of_nonneg_left hx hc]

/-- The cardinal bound before relaxing 90150d to 100000d. It applies
to every finite subset, without assuming that the whole region is finite. -/
theorem short_card (hc : 0 ≤ c) (hs : Summable fun l : L => weight c (l : E))
    (hg : SixBounds L c d) (hscale : c * a ≤ 1500 * d * Real.log 2)
    (hS : ∀ x ∈ S, x ∈ L ∧ Cell L 24 x ∧ ‖x‖ ^ 2 ≤ 60 * a) :
    #S ≤ 2 ^ (90150 * d) := by
  let A := ∑' l : L, weight c ((64 : ℝ) • (l : E))
  have h₀ : Summable (fun l : L => weight c ((64 : ℝ) • (l : E))) := by
    simpa only [zero_add] using coset_summable hs L.zero_mem
  have ha : 0 < A := h₀.tsum_pos (fun _ => Real.exp_nonneg _) 0 (Real.exp_pos _)
  have hx (x : S) :
      A ≤ (2 : ℝ) ^ (90000 * d) * ∑' l : L, weight c ((x : E) + (64 : ℝ) • (l : E)) := by
    obtain ⟨hl, _, hn⟩ := hS _ x.2
    calc
      A = (1 : ℝ) * A := (one_mul _).symm
      _ ≤ (2 : ℝ) ^ (90000 * d) * weight c (x : E) * A :=
        mul_le_mul_of_nonneg_right (short_weight hc hscale hn) ha.le
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (coset_mass_lower hs hl) (by positivity)
  have disjoint := disjoint_mass (S := S) hs (fun x h => ⟨(hS x h).1, (hS x h).2.1⟩)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow, Nat.cast_ofNat]
  refine le_of_mul_le_mul_right ?_ ha
  calc
    (#S : ℝ) * A = ∑ _x : S, A := by rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ ∑ x : S, (2 : ℝ) ^ (90000 * d) *
        ∑' l : L, weight c ((x : E) + (64 : ℝ) • (l : E)) :=
      sum_le_sum (fun x _ => hx x)
    _ ≤ (2 : ℝ) ^ (90000 * d) * ((2 : ℝ) ^ (150 * d) * A) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (disjoint.trans (total_mass hg)) (by positivity)
    _ = _ := by rw [← mul_assoc, ← pow_add, show 90000 * d + 150 * d = 90150 * d by omega]

/-- Produce the actual short cover needed by the dense search. The only
analytic inputs are summability, the six width comparisons and the scale
conversion from the energy units to squared lengths. -/
theorem short_cover_of_mass (hc : 0 ≤ c) (hs : Summable fun l : L => weight c (l : E))
    (hg : SixBounds L c d) (hscale : c * a ≤ 1500 * d * Real.log 2) :
    ∃ S, ShortCover L a (2 ^ (100000 * d)) S := by
  let region : Set E := {x | x ∈ L ∧ Cell L 24 x ∧ ‖x‖ ^ 2 ≤ 60 * a}
  have bound (A : Finset E) (hA : (A : Set E) ⊆ region) : #A ≤ 2 ^ (90150 * d) :=
    short_card hc hs hg hscale (fun _ h => hA h)
  have fin : region.Finite := by
    by_contra h
    obtain ⟨A, hA, hcard⟩ := (Set.not_finite.mp h).exists_subset_card_eq (2 ^ (90150 * d) + 1)
    exact Nat.not_succ_le_self _ (hcard ▸ bound A hA)
  refine ⟨fin.toFinset, fun x hl hcell hn => fin.mem_toFinset.mpr ⟨hl, hcell, hn⟩, ?_⟩
  apply (bound fin.toFinset fin.coe_toFinset.subset).trans
  exact Nat.pow_le_pow_right (by decide) (by omega)

end ShortVectors

/-- Use the *same* family of short representatives in both dense calls.
Here U is the long table and X its enlargement by crossing rectangles.
All length thresholds share the same normalization. -/
theorem dense_bounds_of_mass {U : Finset E} (B : (Fin n → ℤ) →+ E) (hB : B.range = L)
    {c : ℝ} {d : ℕ} (hc : 0 ≤ c) (hs : Summable fun l : L => weight c (l : E))
    (hg : SixBounds L c d) (hscale : c * a ≤ 1500 * d * Real.log 2) (ha : 0 ≤ a)
    (e : Endpoints L U Y D a) (enlarged : Endpoints L X Y D (5 * a))
    (hu : ∀ x ∈ U, x - u ∈ L) (hx : ∀ x ∈ X, x - u ∈ L) (hy : ParityTable L v Y)
    (hd : 750 * (100000 * d) ≤ n) (horder : #Y ≤ #U)
    (hlarge : 2 ^ n ≤ #U * #Y * 2 ^ (100000 * d)) :
    #X * #Y ≤ 2 ^ n * (2 ^ (100000 * d)) ^ 2 ∧
    (#(U + U) + #(U - U)) ^ 25 * 2 ^ (4 * n) ≤ (2 * #U ^ 2) ^ 25 := by
  obtain ⟨_, short⟩ := short_cover_of_mass hc hs hg hscale
  exact ⟨one_count B hB enlarged short ha hx hy.translated,
    dense_perimeter B hB e short ha hu hy hd horder hlarge⟩

end CVP.SameCode
