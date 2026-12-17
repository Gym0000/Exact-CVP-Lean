module

public import CVP.ResidentLoop

/-!
# A compact initial image for the resident correction loop

The score table begins at 30. It is followed by the eight saved registers,
one fuel word, the candidate array, the mutable point, the cleared matrix
and target, and the ordered move array including its initial zero row.
Empty regions occupy no addresses. This describes preloaded memory. The
cost of preparing the image from a serialized input is a separate problem.
-/

@[expose] public section
namespace CVP.ResidentPack

open LinftySVP.Algorithm CVPBase.Distance
open CVP.ResidentFuel

/-- Point address immediately after the candidate workspace. -/
def cp (n N : ℕ) := 30 + N + 9 + N * n

/-- Row-major data with no padding. -/
def layout (m n N : ℕ) : Rows.Layout :=
  ⟨cp n N + n, cp n N + n + m * n, 30 + N + 9, n⟩

/-- The move table follows the target. -/
def up (m n N : ℕ) := (layout m n N).target + m

/-- First address beyond the complete image. -/
def extent (m n N : ℕ) := up m n N + N * n

def register (m n N : ℕ) : ℕ → ℕ
  | 18 => m
  | 19 => n
  | 20 => (layout m n N).matrix
  | 21 => (layout m n N).target
  | 22 => (layout m n N).coeff
  | 23 => n
  | 24 => cp n N
  | 25 => up m n N
  | 26 => 30
  | 27 => N
  | _ => 0

variable {m n N : ℕ}

def vector (z : Fin n → ℤ) (k : ℕ) : ℤ :=
  if h : k < n then z ⟨k,h⟩ else 0

def array (A : Fin m → Fin n → ℤ) (k : ℕ) : ℤ :=
  if h : k/n < m then vector (A ⟨k/n,h⟩) (k%n) else 0

private theorem vector_get (z : Fin n → ℤ) (i : Fin n) : vector z i.val = z i := by
  simp [vector, i.isLt]

private theorem array_get (A : Fin m → Fin n → ℤ) (i : Fin m) (j : Fin n) :
    array A (i.val*n+j.val) = A i j := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have div : (i.val*n+j.val)/n = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  simp only [array, div, i.isLt, ↓reduceDIte, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt j.isLt, vector_get]

private theorem row_lt {i : ℕ} (hi : i < m) (j : Fin n) : i*n+j.val < m*n := by
  have bound := Nat.mul_le_mul_right n (show i+1 ≤ m from hi)
  rw [Nat.succ_mul] at bound
  omega

variable (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
  (c : Fin n → ℤ) (us : List (Fin n → ℤ)) (cap : ℕ)

def word (k : ℕ) : ℤ :=
  let N := (0::us).length
  let l := layout m n N
  if k < 30 then ↑(register m n N k)
  else if k < 30 + N then 0
  else if k < 30 + N + 8 then ↑(register m n N (18 + (k - (30 + N))))
  else if k < l.coeff then ↑cap
  else if k < cp n N then 0
  else if k < l.matrix then vector c (k - cp n N)
  else if k < l.target then
    array (fun i j => clear (denominator B t) (B i j)) (k - l.matrix)
  else if k < up m n N then vector (fun i => clear (denominator B t) (t i)) (k - l.target)
  else array (0::us).get (k - up m n N)

/-- A sparse memory with zeros for scratch space, scores and candidate words. -/
def memory : Memory where
  support := (Finset.range (extent m n (0::us).length)).filter fun k => word B t c us cap k ≠ 0
  toFun := fun k => if k < extent m n (0::us).length then word B t c us cap k else 0
  mem_support_toFun := by
    intro k
    simp only [Finset.mem_filter, Finset.mem_range]
    split <;> simp_all

private theorem memory_apply (k : ℕ) :
    memory B t c us cap k =
      if k < extent m n (0::us).length then word B t c us cap k else 0 := rfl

private theorem registers (k : ℕ) (hk : k < 30) :
    memory B t c us cap k = ↑(register m n (0::us).length k) := by
  simp (disch := omega) only [memory_apply, word, extent, up, layout, cp, ite_eq_left]

theorem fuel :
    memory B t c us cap (30 + (0::us).length + 8) = ↑cap := by
  simp (disch := (try simp only [extent, up, layout, cp]); omega) only
    [memory_apply, word, ite_eq_left, ite_eq_right]

theorem room (m n N : ℕ) : 30 + N + 9 ≤ (layout m n N).coeff := le_rfl

/-- Every cell read by the round, including the backup descriptor, has
the required value in the same finite image. -/
theorem entry :
    let N := (0::us).length
    ResidentRound.Input B t c us (layout m n N) 30 (cp n N) (up m n N)
      (memory B t c us cap) := by
  intro N
  have regs := registers B t c us cap
  refine ⟨⟨⟨le_rfl, regs 18 (by decide), regs 19 (by decide), regs 20 (by decide),
    regs 21 (by decide), regs 22 (by decide), regs 23 (by decide), regs 26 (by decide),
    regs 27 (by decide)⟩, regs 24 (by decide), regs 25 (by decide), ?_, ?_, ?_,
    le_rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, .of_high le_rfl ?_ ?_⟩
  · exact Nat.le_add_right ..
  · exact Nat.le_add_right ..
  · exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  · exact ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)
  · intro i j
    have bound := row_lt i.isLt j
    simp (disch := omega) only [memory_apply, word, N, extent, up, layout, cp, ite_eq_left, ite_eq_right,
      Nat.add_assoc _ (i.val*n) j.val, Nat.add_sub_cancel_left, array_get]
  · intro i
    simp (disch := omega) only [memory_apply, word, N, extent, up, layout, cp, ite_eq_left, ite_eq_right,
      Nat.add_sub_cancel_left, vector_get]
  · intro j
    simp (disch := omega) only [memory_apply, word, N, extent, up, layout, cp, ite_eq_left, ite_eq_right,
      Nat.add_sub_cancel_left, vector_get]
  · intro i u hu j
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hu
    have bound := row_lt hi j
    simp (disch := omega) only [memory_apply, word, N, extent, up, layout, cp, ite_eq_left, ite_eq_right,
      Nat.add_assoc _ (i*n) j.val, Nat.add_sub_cancel_left]
    exact array_get (0::us).get ⟨i,hi⟩ j
  · simp only [layout, N]; omega
  · intro j hj
    rw [regs (18+j) (by omega)]
    simp (disch := omega) only [memory_apply, word, extent, up, layout, cp, ite_eq_left, ite_eq_right,
      Nat.add_sub_cancel_left]
  · exact Nat.le_add_right ..
  · exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)

/-- Largest numerator width, with zero for an empty collection. -/
def numeratorWidth : ℕ :=
  Finset.univ.sup fun i =>
    max (t i).num.natAbs.size (Finset.univ.sup fun j => (B i j).num.natAbs.size)

/-- Largest coefficient width in the point and all the move rows. -/
def coeffWidth : ℕ :=
  Finset.univ.sup fun i : Fin (c::0::us).length =>
    Finset.univ.sup fun j => bits ((c::0::us).get i j)

theorem matrix_bits (i : Fin m) (j : Fin n) :
    (B i j).num.natAbs.size ≤ numeratorWidth B t := by
  unfold numeratorWidth
  exact Finset.le_sup_of_le (Finset.mem_univ i)
    (le_max_of_le_right (Finset.le_sup (f := fun j => (B i j).num.natAbs.size) (Finset.mem_univ j)))

theorem target_bits (i : Fin m) : (t i).num.natAbs.size ≤ numeratorWidth B t := by
  unfold numeratorWidth
  exact Finset.le_sup_of_le (Finset.mem_univ i) (le_max_left ..)

theorem coeff_bits (z : Fin n → ℤ) (hz : z ∈ c::0::us) (j : Fin n) :
    bits (z j) ≤ coeffWidth c us := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hz
  unfold coeffWidth
  exact Finset.le_sup_of_le (Finset.mem_univ i)
    (Finset.le_sup (f := fun j => bits ((c::0::us).get i j)) (Finset.mem_univ j))

/-- The 121-instruction host, with no layout, entry or width assumptions.
This run starts with the packed image already resident. -/
theorem complete :
    let N := (0::us).length
    let steps := stepBound m n N cap
    let mem := memory B t c us cap
    ∃ r, run host (steps+1) (init mem) = PMF.pure r ∧ r.halted = true ∧
      Return B t c us (layout m n N) 30 (cp n N) (up m n N) cap mem r.mem ∧
      r.time ≤ steps * rateBound B t 0 (layout m n N) 30 (cp n N) (up m n N) N cap
        (numeratorWidth B t) (coeffWidth c us + 2*cap) + 1 ∧
      r.peak ≤ space mem + 2 * r.time :=
  ResidentFuel.complete B t c us (entry B t c us cap) (room ..) (fuel B t c us cap)
    (matrix_bits B t) (target_bits B t) (coeff_bits c us c List.mem_cons_self)
    (fun u hu => coeff_bits c us u (List.mem_cons_of_mem _ hu))

/-- A uniform bit bound for data, addresses in the header, and the pass limit. -/
def valueWidth : ℕ :=
  max (max (extent m n (0::us).length).size cap.size)
    (max (numeratorWidth B t + (denominator B t).size) (coeffWidth c us))

private theorem vector_bits {w : ℕ} {z : Fin n → ℤ} (hz : ∀ i, bits (z i) ≤ w) (k : ℕ) :
    bits (vector z k) ≤ w := by
  unfold vector
  split
  · exact hz _
  · exact Nat.zero_le _

private theorem array_bits {w : ℕ} {A : Fin m → Fin n → ℤ}
    (ha : ∀ i j, bits (A i j) ≤ w) (k : ℕ) : bits (array A k) ≤ w := by
  unfold array
  split
  · exact vector_bits (ha _) _
  · exact Nat.zero_le _

private theorem register_le (m n N k : ℕ) : register m n N k ≤ extent m n N := by
  unfold register
  split <;> simp only [extent, up, layout, cp] <;> omega

theorem memory_bits (k : ℕ) : bits (memory B t c us cap k) ≤ valueWidth B t c us cap := by
  let N := (0::us).length
  let w := valueWidth B t c us cap
  have reg (i : ℕ) : bits (↑(register m n N i)) ≤ w :=
    le_max_of_le_left (le_max_of_le_left (Nat.size_le_size (register_le m n N i)))
  have cleared (q : ℚ) (h : q.num.natAbs.size ≤ numeratorWidth B t) :
      bits (clear (denominator B t) q) ≤ w :=
    le_max_of_le_right (le_max_of_le_left ((clear_size ..).trans (Nat.add_le_add_right h _)))
  have coeff (z : Fin n → ℤ) (hz : z ∈ c::0::us) (j : Fin n) : bits (z j) ≤ w :=
    le_max_of_le_right (le_max_of_le_right (coeff_bits c us z hz j))
  simp only [memory_apply, word]
  split
  · split
    · exact reg _
    split
    · exact Nat.zero_le _
    split
    · exact reg _
    split
    · exact le_max_of_le_left (le_max_right ..)
    split
    · exact Nat.zero_le _
    split
    · exact vector_bits (coeff c List.mem_cons_self) _
    split
    · exact array_bits (fun i j => cleared _ (matrix_bits B t i j)) _
    split
    · exact vector_bits (fun i => cleared _ (target_bits B t i)) _
    · exact array_bits (fun i => coeff _ (List.mem_cons_of_mem _ (List.get_mem _ i))) _
  · exact Nat.zero_le _

theorem support_lt {k : ℕ} (hk : k ∈ (memory B t c us cap).support) :
    k < extent m n (0::us).length :=
  Finset.mem_range.mp (Finset.mem_filter.mp hk).1

/-- Only the ten live registers, nine saved words, the point, matrix,
target and original moves can contribute to initial sparse space. -/
theorem support_card :
    (memory B t c us cap).support.card ≤ 19 + n + m*n + m + us.length*n := by
  let N := (0::us).length
  let regs := Finset.Ico 18 28
  let saved := Finset.Ico (30+N) (30+N+9)
  let data := Finset.Ico (cp n N) (up m n N)
  let moves := Finset.Ico (up m n N+n) (extent m n N)
  have sub : (memory B t c us cap).support ⊆ (regs ∪ saved) ∪ (data ∪ moves) := by
    intro k hk
    have hi : k < extent m n N := support_lt B t c us cap hk
    by_contra bad
    simp only [regs, saved, data, moves, Finset.mem_union, Finset.mem_Ico] at bad
    apply Finsupp.mem_support_iff.mp hk
    by_cases low : k < 30
    · rw [registers B t c us cap k low]
      unfold register
      split <;> first | rfl | omega
    by_cases mid : k < cp n N
    · have before : k < 30 + N ∨ 30 + N + 9 ≤ k := by omega
      rw [memory_apply, ite_eq_left hi]
      simp only [word, ite_eq_right low]
      split
      · rfl
      split
      · omega
      split
      · simp only [layout] at *
        omega
      rfl
    have ht : up m n N ≤ k := by omega
    let j : Fin n := ⟨k - up m n N, by omega⟩
    have zero := (entry B t c us cap).source.moves 0 0 rfl j
    change memory B t c us cap (up m n N + 0*n + (k - up m n N)) = 0 at zero
    simpa only [Nat.zero_mul, Nat.add_zero, Nat.add_sub_of_le ht] using zero
  have count := (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (Finset.card_union_le ..) (Finset.card_union_le ..)))
  simp only [regs, saved, data, moves, Nat.card_Ico, extent, up, layout, cp, N,
    List.length_cons, Nat.succ_mul] at count
  omega

/-- Each nonzero word is charged for its address, value and tag. -/
def inputSpace : ℕ :=
  (19 + n + m*n + m + us.length*n) *
    ((extent m n (0::us).length).size + valueWidth B t c us cap + 1)

theorem space_le : space (memory B t c us cap) ≤ inputSpace B t c us cap := by
  let mem := memory B t c us cap
  let E := extent m n (0::us).length
  let w := valueWidth B t c us cap
  change mem.support.sum (fun a => addressBits a + bits (mem a) + 1) ≤ _
  calc
    _ ≤ ∑ _a ∈ mem.support, (E.size + w + 1) := by
      apply Finset.sum_le_sum
      intro a ha
      have addr : addressBits a ≤ E.size := Nat.size_le_size (support_lt B t c us cap ha).le
      exact Nat.add_le_add_right (Nat.add_le_add addr (memory_bits B t c us cap a)) _
    _ = mem.support.card * (E.size + w + 1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (support_card B t c us cap)

end CVP.ResidentPack
