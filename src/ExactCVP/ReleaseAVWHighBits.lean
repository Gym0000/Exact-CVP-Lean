module

public import ExactCVP.ReleaseAVWInterface

/-!
# Binary equality tests as Exact Triangle instances

The input uses CA[k,i], while the imported machine
problem expects AC[i,k]. Padding repeats vertex zero independently in
each part. The checked input bound concerns the actual row-major lists.
The second half counts bad multipliers with a finite injection and
specializes the bound to the trial at P^10, with at most 4hN^3 tests.
-/

@[expose] public section

namespace CVP.Checks.AVW.HighBits
open EndStatement

abbrev Edge (n : Nat) := Fin n → Fin n → Int

variable {N P : Nat} {H D : Int}

/-- Every possible ordinary sum congruent to 0, -1 or -2.
The largest possible ordinary sum is 3H - 3. -/
def targets (H : Int) : List Int := [0, H-2, H-1, H, 2*H-2, 2*H-1, 2*H]

def passes (H s : Int) : Prop :=
  s % H = 0 ∨ s % H = H - 1 ∨ s % H = H - 2

private theorem stripes {s : Int} (h : 0 ≤ s) (u : s < 3*H) :
    s % H = s ∨ s % H = s - H ∨ s % H = s - 2*H := by
  by_cases h₀ : s < H
  · exact .inl (Int.emod_eq_of_lt h h₀)
  by_cases h₁ : s < 2*H
  · have e := Int.add_emod_right (s-H) H
    rw [Int.sub_add_cancel] at e
    exact .inr (.inl (e.trans (Int.emod_eq_of_lt (by omega) (by omega))))
  · have e := Int.add_mul_emod_self_right (s-2*H) 2 H
    rw [Int.sub_add_cancel] at e
    exact .inr (.inr (e.trans (Int.emod_eq_of_lt (by omega) (by omega))))

theorem passes_iff_mem {s : Int} (hH : 3 ≤ H) (h : 0 ≤ s) (u : s ≤ 3*(H-1)) :
    passes H s ↔ s ∈ targets H := by
  have r := stripes h (show s < 3*H by omega)
  have lo := Int.emod_nonneg s (show H ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos s (show 0 < H by omega)
  simp only [passes, targets, List.mem_cons, List.not_mem_nil, or_false]
  omega

def high (H D r w : Int) : Int := (r*w % (H*D)) / D

theorem high_range (hH : 0 < H) (hD : 0 < D) (r w : Int) :
    0 ≤ high H D r w ∧ high H D r w < H := by
  have h := Int.mul_pos hH hD
  exact ⟨Int.ediv_nonneg (Int.emod_nonneg _ (by omega)) (by omega),
    Int.ediv_lt_of_lt_mul hD (Int.emod_lt_of_pos _ h)⟩

/-- The low remainders add up to a number in [0,3D). -/
private theorem split (hD : 0 < D) (r a b c : Int) (H : Int) :
    ∃ t : Int, 0 ≤ t ∧ t < 3*D ∧
      r*a % (H*D) + r*b % (H*D) + r*c % (H*D) =
        t + (high H D r a + high H D r b + high H D r c)*D := by
  let x := r*a % (H*D)
  let y := r*b % (H*D)
  let z := r*c % (H*D)
  have small (w : Int) : 0 ≤ w % D ∧ w % D < D :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hD⟩
  have hx := small x
  have hy := small y
  have hz := small z
  refine ⟨x%D + y%D + z%D, by omega, by omega, ?_⟩
  change x+y+z = x%D + y%D + z%D + (x/D + y/D + z/D)*D
  rw [Int.mul_comm _ D, Int.mul_add, Int.mul_add]
  have h₁ := Int.emod_add_mul_ediv x D
  have h₂ := Int.emod_add_mul_ediv y D
  have h₃ := Int.emod_add_mul_ediv z D
  omega

private theorem mod_sum (r a b c m : Int) :
    (r*a%m + r*b%m + r*c%m) % m = r*(a+b+c) % m := by
  rw [Int.add_emod_emod, ← Int.emod_add_emod (r*a%m + r*b%m) m (r*c), ← Int.add_emod,
    Int.emod_add_emod, Int.mul_add, Int.mul_add]

/-- A true equation is preserved for every multiplier, including zero.
The edge from which the original target was subtracted may be negative. -/
theorem true_passes (hH : 3 ≤ H) (hD : 0 < D) (r a b c : Int) (eq : a+b+c = 0) :
    passes H (high H D r a + high H D r b + high H D r c) := by
  have hm := Int.mul_pos (show 0 < H by omega) hD
  let m := H*D
  let x := r*a%m + r*b%m + r*c%m
  have hx : x%m = 0 := by
    unfold x
    rw [mod_sum, eq, Int.mul_zero, Int.zero_emod]
  have small (w : Int) : 0 ≤ w%m ∧ w%m < m :=
    ⟨Int.emod_nonneg _ (by unfold m; omega), Int.emod_lt_of_pos _ hm⟩
  obtain ⟨t, ht, ht', he⟩ := split hD r a b c H
  let s := high H D r a + high H D r b + high H D r c
  have e : x = t + s*D := he
  have hmod : x = 0 ∨ x = m ∨ x = 2*m := by
    have xa := small (r*a)
    have xb := small (r*b)
    have xc := small (r*c)
    have u : 0 ≤ x ∧ x < 3*m := by unfold x; omega
    have := stripes u.1 u.2
    omega
  have quotient : x/D = t/D + s := by
    rw [e, Int.add_mul_ediv_right _ _ (by omega)]
  have t₁ := Int.ediv_nonneg ht (show 0 ≤ D by omega)
  have t₂ := Int.ediv_lt_of_lt_mul hD ht'
  have q : x/D = 0 ∨ x/D = H ∨ x/D = 2*H := by
    rcases hmod with h|h|h
    · rw [h, Int.zero_ediv]; exact .inl rfl
    · rw [h, Int.mul_ediv_cancel H (show D ≠ 0 by omega)]; exact .inr (.inl rfl)
    · rw [h, show 2*m = 2*H*D from (Int.mul_assoc ..).symm,
          Int.mul_ediv_cancel _ (show D ≠ 0 by omega)]; exact .inr (.inr rfl)
  have h₁ := high_range (by omega : 0 < H) hD r a
  have h₂ := high_range (by omega : 0 < H) hD r b
  have h₃ := high_range (by omega : 0 < H) hD r c
  have safe : 0 ≤ s ∧ s ≤ 3*(H-1) := by unfold s; omega
  apply (passes_iff_mem hH safe.1 safe.2).mpr
  simp only [targets, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- A pass forces the signed five-block window of the collision analysis.
This implication alone makes no distributional assumption on r. -/
theorem pass_window (hD : 0 < D) (r a b c : Int)
    (ok : passes H (high H D r a + high H D r b + high H D r c)) :
    ∃ v : Int, -2*D ≤ v ∧ v < 3*D ∧ r*(a+b+c) % (H*D) = v % (H*D) := by
  obtain ⟨t, ht, hu, he⟩ := split hD r a b c H
  let s := high H D r a + high H D r b + high H D r c
  have claim : ∃ l k : Int, 0 ≤ k ∧ k ≤ 2 ∧ s = l*H - k := by
    change passes H s at ok
    unfold passes at ok
    rw [Int.emod_def, Int.mul_comm H] at ok
    rcases ok with h|h|h
    · exact ⟨s/H, 0, by decide, by decide, by omega⟩
    · exact ⟨s/H+1, 1, by decide, by decide, by rw [Int.add_mul, Int.one_mul]; omega⟩
    · exact ⟨s/H+1, 2, by decide, by decide, by rw [Int.add_mul, Int.one_mul]; omega⟩
  obtain ⟨l, k, hk, hk', ek⟩ := claim
  have h₁ := Int.mul_nonneg hk (show 0 ≤ D by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_right hk' (show 0 ≤ D by omega)
  refine ⟨t-k*D, by omega, by omega, ?_⟩
  rw [← mod_sum, he]
  change (t+s*D)%(H*D) = _
  rw [ek, Int.sub_mul, Int.mul_assoc,
    show t+(l*(H*D)-k*D) = t-k*D + l*(H*D) by omega, Int.add_mul_emod_self_right]

def duplicate (hN : 0 < N) (i : Fin P) : Fin N :=
  if hi : i.val < N then ⟨i.val, hi⟩ else ⟨0, hN⟩

theorem duplicate_original (hN : 0 < N) (fit : N ≤ P) (i : Fin N) :
    duplicate hN (Fin.castLE fit i) = i := by
  simp [duplicate, i.isLt]

/-- The third matrix of the upstream instance is AC, indexed by i,k. -/
def instanceOf (P : Nat) (hN : 0 < N) (A B C : Edge N) (rhs : Int) :
    ExactTriangle.Instance P :=
  ((fun i j => A (duplicate hN i) (duplicate hN j) - rhs),
   (fun j k => B (duplicate hN j) (duplicate hN k)),
   (fun i k => C (duplicate hN k) (duplicate hN i)))

def total (A B C : Edge N) (i j k : Fin N) : Int := A i j + B j k + C k i

theorem padded_iff (hN : 0 < N) (fit : N ≤ P) (A B C : Edge N) (rhs : Int) :
    ExactTriangle.yes (instanceOf P hN A B C rhs) ↔
      ∃ i j k : Fin N, total A B C i j k = rhs := by
  change (∃ i j k : Fin P,
    A (duplicate hN i) (duplicate hN j) - rhs +
    B (duplicate hN j) (duplicate hN k) + C (duplicate hN k) (duplicate hN i) = 0) ↔ _
  constructor
  · rintro ⟨i, j, k, he⟩
    refine ⟨duplicate hN i, duplicate hN j, duplicate hN k, ?_⟩
    unfold total
    omega
  · rintro ⟨i, j, k, he⟩
    refine ⟨Fin.castLE fit i, Fin.castLE fit j, Fin.castLE fit k, ?_⟩
    rw [duplicate_original, duplicate_original, duplicate_original]
    unfold total at he
    omega

def InRange (H : Int) (A : Edge N) : Prop :=
  ∀ i j, 0 ≤ A i j ∧ A i j < H

theorem tests_iff (hN : 0 < N) (fit : N ≤ P) (hH : 3 ≤ H)
    {A B C : Edge N} (ha : InRange H A) (hb : InRange H B) (hc : InRange H C) :
    (∃ rhs ∈ targets H, ExactTriangle.yes (instanceOf P hN A B C rhs)) ↔
      ∃ i j k, passes H (total A B C i j k) := by
  have eq (i j k : Fin N) : passes H (total A B C i j k) ↔ total A B C i j k ∈ targets H := by
    have hi := ha i j
    have hj := hb j k
    have hk := hc k i
    unfold total
    exact passes_iff_mem hH (by omega) (by omega)
  constructor
  · rintro ⟨rhs, h, ok⟩
    obtain ⟨i,j,k,rfl⟩ := (padded_iff hN fit A B C rhs).mp ok
    exact ⟨i, j, k, (eq i j k).mpr h⟩
  · rintro ⟨i, j, k, ok⟩
    exact ⟨_, (eq i j k).mp ok, (padded_iff hN fit A B C _).mpr ⟨i,j,k,rfl⟩⟩

private theorem row_bound {A : Edge P} (bound : ∀ i j, (A i j).natAbs ≤ P^11)
    {a : Int} (h : a ∈ rowByRow A) : a.natAbs ≤ P^11 := by
  obtain ⟨row, hrow, hcell⟩ := List.mem_flatten.mp h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hcell
  exact bound i j

def blocks (P : Nat) : Int := ↑(P^10 : Nat)

theorem blocks_ge (hp : 2 ≤ P) : 3 ≤ blocks P := by
  have h := Nat.pow_le_pow_left hp 10
  unfold blocks
  omega

private theorem twice_blocks_le (hp : 2 ≤ P) : 2 * blocks P ≤ ↑(P^11 : Nat) := by
  have h := Nat.mul_le_mul_left (P^10) hp
  rw [show P^11 = P^10 * P from Nat.pow_succ P 10]
  unfold blocks
  omega

theorem weights (hN : 0 < N) (hp : 2 ≤ P)
    {A B C : Edge N} (ha : InRange (blocks P) A) (hb : InRange (blocks P) B)
    (hc : InRange (blocks P) C) {rhs : Int} (hr : rhs ∈ targets (blocks P)) :
    ∀ a ∈ ExactTriangle.input (instanceOf P hN A B C rhs), a.natAbs ≤ P^11 := by
  have two := twice_blocks_le hp
  have pos := blocks_ge hp
  have bnd : 0 ≤ rhs ∧ rhs ≤ 2*blocks P := by
    simp only [targets, List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  intro a hex
  change a ∈ rowByRow (fun i j : Fin P => A (duplicate hN i) (duplicate hN j) - rhs)
    ++ rowByRow (fun j k : Fin P => B (duplicate hN j) (duplicate hN k))
    ++ rowByRow (fun i k : Fin P => C (duplicate hN k) (duplicate hN i)) at hex
  rcases List.mem_append.mp hex with h|h
  · rcases List.mem_append.mp h with h'|h'
    · refine row_bound (fun i j => ?_) h'
      have := ha (duplicate hN i) (duplicate hN j)
      omega
    · refine row_bound (fun j k => ?_) h'
      have := hb (duplicate hN j) (duplicate hN k)
      omega
  · refine row_bound (fun i k => ?_) h
    have := hc (duplicate hN k) (duplicate hN i)
    omega

def hashEdges (P : Nat) (D r : Int) (A : Edge N) : Edge N :=
  fun i j => high (blocks P) D r (A i j)

theorem hash_range (hp : 2 ≤ P) (hd : 0 < D) (r : Int) (A : Edge N) :
    InRange (blocks P) (hashEdges P D r A) :=
  fun _ _ => high_range (Int.lt_of_lt_of_le (by decide) (blocks_ge hp)) hd _ _

/-- Actual acceptance, including the size header and the row-major layout. -/
def accepts (x : ExactTriangle.Instance P) (code : List Instr) (W fuel : Nat) : Prop :=
  ∃ m, exec code fuel 0 (loadWords W ((P : Int) :: ExactTriangle.input x)) = some (true, m)

theorem accepts_iff {x : ExactTriangle.Instance P} {code : List Instr} {W fuel : Nat}
    (h : ExactTriangle.SolvedBy x code W fuel) :
    accepts x code W fuel ↔ ExactTriangle.yes x := by
  obtain ⟨verdict,m,run,ok,_⟩ := h
  constructor
  · rintro ⟨m',e⟩
    rw [run] at e
    exact ok.mp (congrArg Prod.fst (Option.some.inj e))
  · intro hyes
    exact ⟨m, (ok.mpr hyes) ▸ run⟩

/-- If all nonzero differences avoid the five-block window, the whole
test is exact. The premise needs only triples in the original block. -/
theorem faithful {r : Int} (hp : 2 ≤ P) (hd : 0 < D) (A B C : Edge N)
    (good : ∀ i j k, (∃ v : Int, -2*D ≤ v ∧ v < 3*D ∧
      r * total A B C i j k % (blocks P * D) = v % (blocks P * D)) → total A B C i j k = 0) :
    let f := hashEdges (N := N) P D r
    (∃ i j k, passes (blocks P) (total (f A) (f B) (f C) i j k)) ↔
      ∃ i j k, total A B C i j k = 0 := by
  intro f
  constructor
  · rintro ⟨i,j,k,ok⟩
    exact ⟨i,j,k,good i j k (pass_window hd r (A i j) (B j k) (C k i) ok)⟩
  · rintro ⟨i,j,k,eq⟩
    exact ⟨i,j,k,true_passes (blocks_ge hp) hd r (A i j) (B j k) (C k i) eq⟩

/-- One program, slope and time envelope work for every block and trial.
The upstream proof is still a premise of this conditional client.
This does not claim to run the simulator on the log-cost machine. -/
theorem solved_tests (h19 : EndStatement.Theorem_19) :
    ∃ (code : List Instr) (b : Nat) (T : Nat → Nat), BigO T (3 - ε_T) ∧
    ∀ (N P : Nat) (hN : 0 < N), N ≤ P → 2 ≤ P →
    ∀ (D r : Int), 0 < D → ∀ (A B C : Edge N) (W : Nat), b * (Nat.log2 P + 1) ≤ W →
      let f := hashEdges (N := N) P D r
      let query := instanceOf P hN (f A) (f B) (f C)
      (∀ rhs ∈ targets (blocks P), ExactTriangle.SolvedBy (query rhs) code W (T P)) ∧
      ((∃ rhs ∈ targets (blocks P), accepts (query rhs) code W (T P)) ↔
        ∃ i j k, passes (blocks P) (total (f A) (f B) (f C) i j k)) := by
  obtain ⟨code,b,T,hT,sol⟩ := forWeightEleven h19
  refine ⟨code,b,T,hT,?_⟩
  intro N P hN fit hp D r hd A B C W hw f query
  have ha := hash_range hp hd r A
  have hb := hash_range hp hd r B
  have hc := hash_range hp hd r C
  have solved : ∀ rhs ∈ targets (blocks P), ExactTriangle.SolvedBy (query rhs) code W (T P) :=
    fun _ hr => sol P _ (weights hN hp ha hb hc hr) W hw
  refine ⟨solved, Iff.trans ?_ (tests_iff hN fit (blocks_ge hp) ha hb hc)⟩
  constructor
  · rintro ⟨rhs,hr,yes⟩
    exact ⟨rhs,hr,(accepts_iff (solved rhs hr)).mp yes⟩
  · rintro ⟨rhs,hr,yes⟩
    exact ⟨rhs,hr,(accepts_iff (solved rhs hr)).mpr yes⟩

end CVP.Checks.AVW.HighBits

/-! ## Counting collisions for a signed difference -/

namespace CVP.Checks.AVW.HighBits

private theorem divisor_pow_two {g m : Nat} (h : g ∣ 2^m) : ∃ i, g = 2^i := by
  induction m generalizing g with
  | zero => exact ⟨0, Nat.eq_one_of_dvd_one h⟩
  | succ m ih =>
    rw [Nat.pow_succ] at h
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp h
    obtain ⟨i,rfl⟩ := ih ha
    have l := Nat.pos_of_dvd_of_pos hb (by decide)
    have u := Nat.le_of_dvd (by decide) hb
    rcases (show b = 1 ∨ b = 2 by omega) with rfl|rfl
    · exact ⟨i, Nat.mul_one _⟩
    · exact ⟨i+1, (Nat.pow_succ _ _).symm⟩

private theorem gcd_divides {H D : Nat} {e : Int} (hH : ∃ j, H = 2^j)
    (hD : ∃ j, D = 2^j) (hne : e ≠ 0) (hs : e.natAbs < D) :
    Nat.gcd (H*D) e.natAbs ∣ D := by
  obtain ⟨j, rfl⟩ := hH
  obtain ⟨k, rfl⟩ := hD
  rw [← Nat.pow_add]
  have h := Nat.gcd_dvd_left (2^(j+k)) e.natAbs
  obtain ⟨i, hi⟩ := divisor_pow_two h
  have le := Nat.le_of_dvd (show 0 < e.natAbs by omega) (Nat.gcd_dvd_right (2^(j+k)) e.natAbs)
  rw [hi] at le ⊢
  exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega))

private def shifted (e : Int) (M D r : Nat) : Nat :=
  (((r : Int) * e + 2 * (D : Int)) % (M : Int)).toNat

private theorem shifted_dvd {e : Int} {M D : Nat} (hM : 0 < M) (hg : Nat.gcd M e.natAbs ∣ D)
    (r : Nat) : Nat.gcd M e.natAbs ∣ shifted e M D r := by
  have hp : (0 : Int) < ↑M := by omega
  have h₁ := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left M e.natAbs)
  have h₂ := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right M e.natAbs))
  have h₃ := Int.ofNat_dvd.mpr hg
  rw [← Int.ofNat_dvd, shifted, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_def]
  exact Int.dvd_sub (Int.dvd_add (Int.dvd_mul_of_dvd_right h₂) (Int.dvd_mul_of_dvd_right h₃))
    (Int.dvd_mul_of_dvd_left h₁)

private theorem shifted_lt {e : Int} {M D r : Nat} (hM : 5*D ≤ M)
    (h : ∃ v : Int, -2*(D : Int) ≤ v ∧ v < 3*D ∧
      (r : Int)*e % (M : Int) = v % (M : Int)) : shifted e M D r < 5*D := by
  obtain ⟨v, lo, hi, eq⟩ := h
  have h₀ : (0 : Int) ≤ v + 2*D := by omega
  have h₁ : v + 2*(D : Int) < (M : Int) := by omega
  rw [shifted, Int.add_emod, eq, ← Int.add_emod, Int.emod_eq_of_lt h₀ h₁]
  omega

private theorem divides_difference {e : Int} {M D i j : Nat}
    (hp : 0 < M) (hij : i ≤ j) (eq : shifted e M D i = shifted e M D j) :
    (M / Nat.gcd M e.natAbs) ∣ j-i := by
  let g := Nat.gcd M e.natAbs
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hp
  have eq' := congrArg (fun x : Nat => (x : Int)) eq
  dsimp [shifted] at eq'
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))] at eq'
  have hd : (M : Int) ∣ (↑(j-i) : Int)*e := by
    rw [Int.natCast_sub hij, Int.sub_mul]
    have h := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq'.symm
    exact Int.dvd_iff_emod_eq_zero.mpr (by
      rw [show (j:Int)*e - (i:Int)*e = (↑j*e + 2*↑D) - (↑i*e + 2*↑D) by omega]
      exact h)
  have h : M ∣ e.natAbs * (j-i) := by
    have h' := Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hd)
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm] at h'
    exact h'
  have cop := Nat.coprime_div_gcd_div_gcd hg
  apply cop.dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), ← Nat.mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact h

private theorem nodup_le {l u : List Nat} (nd : l.Nodup) (sub : l ⊆ u) :
    l.length ≤ u.length := by
  induction l generalizing u with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨notin, nd'⟩ := List.nodup_cons.mp nd
    have h : a ∈ u := sub List.mem_cons_self
    have sm : l ⊆ u.erase a := by
      intro b hb
      have ne : b ≠ a := by intro e; subst b; exact notin hb
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem a hb))
    have e := ih nd' sm
    rw [List.length_erase_of_mem h] at e
    have := List.length_pos_of_mem h
    rw [List.length_cons]
    omega

/-- A signed window of length 5D catches at most 5D distinct multipliers
in a period HD. Assign a slot to each multiplier by shifting its residue
into [0,5D) and adding its quotient by HD/g, where g = gcd(HD,|e|).
The residue is a multiple of g and the quotient is smaller than g. -/
theorem window_count {H D : Nat} {e : Int}
    (hH : ∃ j, H = 2^j) (hD : ∃ j, D = 2^j) (hw : 5 ≤ H)
    (hne : e ≠ 0) (hs : e.natAbs < D)
    (rs : List Nat) (nd : rs.Nodup)
    (hit : ∀ r ∈ rs, r < H*D ∧ ∃ v : Int, -2*(D : Int) ≤ v ∧ v < 3*D ∧
      (r : Int)*e % (↑(H*D) : Int) = v % (↑(H*D) : Int)) : rs.length ≤ 5*D := by
  let M := H*D
  let g := Nat.gcd M e.natAbs
  let L := M/g
  let q := fun r : Nat => r/L
  let f := fun r : Nat => shifted e M D r + q r
  have wide : 5*D ≤ M := Nat.mul_le_mul_right D hw
  have hM : 0 < M := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hM
  have hL : 0 < L := Nat.div_pos (Nat.le_of_dvd hM (Nat.gcd_dvd_left _ _)) hg
  have eq : g*L = M := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgD : g ∣ D := gcd_divides hH hD hne hs
  have small (r : Nat) (hr : r ∈ rs) : q r < g :=
    (Nat.div_lt_iff_lt_mul hL).mpr (by rw [eq]; exact (hit r hr).1)
  have index (r : Nat) (hr : r ∈ rs) : f r % g = q r := by
    have hm : shifted e M D r % g = 0 := Nat.mod_eq_zero_of_dvd (shifted_dvd hM hgD r)
    dsimp [f]
    rw [Nat.add_mod, hm, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (small r hr)]
  have inj (i j : Nat) (hi : i ∈ rs) (hj : j ∈ rs) (le : i ≤ j) (hf : f i = f j) : i = j := by
    have eqQ : q i = q j := (index i hi).symm.trans ((congrArg (· % g) hf).trans (index j hj))
    have eqS : shifted e M D i = shifted e M D j := by
      dsimp only [f] at hf
      rw [eqQ] at hf
      exact Nat.add_right_cancel hf
    have dv : L ∣ j-i := divides_difference hM le eqS
    have ie : i%L + L*(q i) = i := Nat.mod_add_div i L
    have je : j%L + L*(q j) = j := Nat.mod_add_div j L
    rw [eqQ] at ie
    have hdiff : j-i < L := by have := Nat.mod_lt j hL; omega
    have := Nat.eq_zero_of_dvd_of_lt dv hdiff
    omega
  have unique : (rs.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro i j hi hj ne hf
    rcases Nat.le_total i j with h|h
    · exact ne (inj i j hi hj h hf)
    · exact ne (inj j i hj hi h hf.symm).symm
  have subset : rs.map f ⊆ List.range (5*D) := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    have h := shifted_lt wide (hit r hr).2
    have hdv : g ∣ 5*D - shifted e M D r :=
      Nat.dvd_sub (Nat.dvd_trans hgD (Nat.dvd_mul_left _ _)) (shifted_dvd hM hgD r)
    have le := Nat.le_of_dvd (by omega) hdv
    have hq := small r hr
    rw [List.mem_range]
    unfold f
    omega
  have h := nodup_le unique subset
  simpa using h

/-- The finite list used for counting only. The program draws a single
multiplier and does not enumerate this list. -/
def passingMultipliers (H D : Nat) (a b c : Int) : List Nat :=
  (List.range (H*D)).filter fun r =>
    let f := high H D r
    let u := (f a + f b + f c) % (H : Int)
    decide (u = 0 ∨ u = (H : Int) - 1 ∨ u = (H : Int) - 2)

/-- At most 5D of the HD equally likely multipliers pass a false equality.
No cancellation of the signed difference modulo HD is assumed. -/
theorem false_pass_count {H D : Nat} {a b c : Int}
    (hH : ∃ j, H = 2^j) (hD : ∃ j, D = 2^j) (hw : 5 ≤ H)
    (hne : a+b+c ≠ 0) (hs : (a+b+c).natAbs < D) :
    (passingMultipliers H D a b c).length ≤ 5 * D := by
  apply window_count hH hD hw hne hs
  · exact List.Pairwise.filter _ List.nodup_range
  intro r hr
  obtain ⟨hr',ok⟩ := List.mem_filter.mp hr
  refine ⟨List.mem_range.mp hr', ?_⟩
  rw [Int.natCast_mul]
  apply pass_window (show 0 < (D : Int) by omega) (r : Int) a b c
  simpa only [decide_eq_true_eq, passes] using ok

/-! ## A shared multiplier for a fixed path -/

abbrev Triple := Int × Int × Int

def difference (q : Triple) : Int := q.1 + q.2.1 + q.2.2

/-- All false tests in a fixed collection, with the same multiplier used
throughout the collection. Each multiplier is counted at most once. -/
def bad (H D : Nat) (qs : List Triple) : List Nat :=
  (List.range (H*D)).filter fun r => qs.any fun q =>
    let f := high H D r
    let u := (f q.1 + f q.2.1 + f q.2.2) % (H : Int)
    decide (difference q ≠ 0 ∧ (u = 0 ∨ u = (H : Int)-1 ∨ u = (H : Int)-2))

theorem bad_iff {H D r : Nat} {qs : List Triple} :
    r ∈ bad H D qs ↔ r < H*D ∧
      ∃ q ∈ qs, difference q ≠ 0 ∧
        passes H (high H D r q.1 + high H D r q.2.1 + high H D r q.2.2) := by
  simp only [bad, List.mem_filter, List.mem_range, List.any_eq_true, decide_eq_true_eq, passes]

theorem outside_bad {H D r : Nat} (hw : 5 ≤ H) (hd : 0 < D)
    {qs : List Triple} (hr : r < H*D) (ok : r ∉ bad H D qs) (q : Triple) (hq : q ∈ qs) :
    passes H (high H D r q.1 + high H D r q.2.1 + high H D r q.2.2) ↔
      difference q = 0 := by
  constructor
  · intro hp
    by_cases he : difference q = 0
    · exact he
    exact False.elim (ok (bad_iff.mpr ⟨hr,q,hq,he,hp⟩))
  · exact true_passes (by omega) (by omega) _ _ _ _

private def oneBad (H D : Nat) (q : Triple) : List Nat :=
  if difference q = 0 then [] else passingMultipliers H D q.1 q.2.1 q.2.2

theorem bad_count {H D : Nat} (hH : ∃ j, H = 2^j) (hD : ∃ j, D = 2^j) (hw : 5 ≤ H)
    (qs : List Triple) (hs : ∀ q ∈ qs, (difference q).natAbs < D) :
    (bad H D qs).length ≤ qs.length * (5*D) := by
  have sub : bad H D qs ⊆ qs.flatMap (oneBad H D) := by
    intro r hr
    obtain ⟨hr',q,hq,hne,passed⟩ := bad_iff.mp hr
    refine List.mem_flatMap.mpr ⟨q,hq,?_⟩
    rw [oneBad, ite_eq_right hne]
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hr',?_⟩
    simpa only [decide_eq_true_eq, passes] using passed
  have nd : (bad H D qs).Nodup := List.Pairwise.filter _ List.nodup_range
  apply Nat.le_trans (nodup_le nd sub)
  clear sub nd
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hl : (oneBad H D q).length ≤ 5*D := by
      unfold oneBad
      split
      · exact Nat.zero_le _
      · next hn => exact false_pass_count hH hD hw hn (hs q List.mem_cons_self)
    have ht := ih (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

/-- Page 9. A predetermined family of at most 4hN³ comparisons has
failure fraction at most 5/16, even with a shared multiplier. Use the
family indexed by the *true* minima, not an adaptive list depending on r. -/
theorem block_failure {h N P : Nat} (hp : 2 ≤ P) (nle : N ≤ P) (hle : h ≤ P)
    (power : ∃ j, P = 2^j) (qs : List Triple)
    (len : qs.length ≤ 4*h*N^3)
    (small : ∀ q ∈ qs, (difference q).natAbs < 2^(h+3)) :
    16 * (bad (P^10) (2^(h+3)) qs).length ≤ 5 * (P^10 * 2^(h+3)) := by
  have hpw : ∃ j, P^10 = 2^j := by
    obtain ⟨j,hj⟩ := power
    exact ⟨j*10, by rw [hj,Nat.pow_mul]⟩
  have hw : 5 ≤ P^10 := Nat.le_trans (by decide : 5 ≤ 2^10) (Nat.pow_le_pow_left hp 10)
  have bound := bad_count hpw ⟨h+3,rfl⟩ hw qs small
  have product : 64 * (h*N^3) ≤ P^10 := by
    have p6 : 64 ≤ P^6 := Nat.pow_le_pow_left hp 6
    have p4 : h*N^3 ≤ P^4 := by
      rw [show P^4 = P*P^3 from Nat.pow_succ']
      exact Nat.mul_le_mul hle (Nat.pow_le_pow_left nle 3)
    exact Nat.le_trans (Nat.mul_le_mul p6 p4) (Nat.le_of_eq (Nat.pow_add P 6 4).symm)
  let d := 2^(h+3)
  calc
    _ ≤ 16*(4*h*N^3*(5*d)) :=
      Nat.mul_le_mul_left 16 (Nat.le_trans bound (Nat.mul_le_mul_right _ len))
    _ = 5*(64*(h*N^3)*d) := by rw [show 64 = 16*4 by decide]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right _ product)

/-! ## Application to shifted edge tests -/

open EndStatement

/-- Move a tested target into the first edge. Here a,b,c are the already
shifted nonnegative edge weights. For the true previous minimum m, its
upper bound holds for every triple, regardless of which query succeeds. -/
theorem difference_lt {h a b c m offset : Nat}
    (ha : a < 2^h) (hb : b < 2^h) (hc : c < 2^h) (ho : offset < 4)
    (hm : m ≤ a/2 + b/2 + c/2) :
    (difference ((a : Int) - ↑(2*m+offset), ↑b, ↑c)).natAbs < 2^(h+3) := by
  rw [Nat.pow_add]
  simp only [difference]
  omega

/-- A single word-RAM witness for all trials, including all seven calls
of every test on the fixed path. The list qs can depend on the input
but is fixed before r. The full AVW theorem remains an explicit premise. -/
theorem block_queries (h19 : EndStatement.Theorem_19) :
    ∃ (code : List Instr) (b : Nat) (T : Nat → Nat), BigO T (3 - ε_T) ∧
    ∀ (N P h : Nat) (hN : 0 < N), N ≤ P → 2 ≤ P → h ≤ P → (∃ j, P = 2^j) →
    ∀ qs : List Triple, qs.length ≤ 4*h*N^3 →
      (∀ q ∈ qs, (difference q).natAbs < 2^(h+3)) →
    let H := P^10
    let D := 2^(h+3)
    16 * (bad H D qs).length ≤ 5 * (H * D) ∧
    ∀ r : Nat, r < H*D → r ∉ bad H D qs →
    ∀ A B C : Edge N, (∀ i j k, (A i j, B j k, C k i) ∈ qs) →
    ∀ W : Nat, b * (Nat.log2 P + 1) ≤ W →
      let f := hashEdges (N := N) P D r
      let query := instanceOf P hN (f A) (f B) (f C)
      (∀ rhs ∈ targets (blocks P), ExactTriangle.SolvedBy (query rhs) code W (T P)) ∧
      ((∃ rhs ∈ targets (blocks P), accepts (query rhs) code W (T P)) ↔
        ∃ i j k, total A B C i j k = 0) := by
  obtain ⟨code,b,T,hT,solve⟩ := solved_tests h19
  refine ⟨code,b,T,hT,?_⟩
  intro N P h hN fit hp hle power qs len small H D
  refine ⟨block_failure hp fit hle power qs len small, ?_⟩
  intro r hr good A B C inPath W hw f query
  have hd : 0 < D := Nat.two_pow_pos _
  have five : 5 ≤ H := Nat.le_trans (by decide : 5 ≤ 2^10) (Nat.pow_le_pow_left hp 10)
  have correct (i j k : Fin N) :
      passes (blocks P) (total (f A) (f B) (f C) i j k) ↔ total A B C i j k = 0 :=
    outside_bad five hd hr good _ (inPath i j k)
  obtain ⟨halts,exactHash⟩ := solve N P hN fit hp D r (by omega) A B C W hw
  refine ⟨halts,exactHash.trans ?_⟩
  exact ⟨fun ⟨i,j,k,hp⟩ => ⟨i,j,k,(correct i j k).mp hp⟩,
    fun ⟨i,j,k,eq⟩ => ⟨i,j,k,(correct i j k).mpr eq⟩⟩

end CVP.Checks.AVW.HighBits
