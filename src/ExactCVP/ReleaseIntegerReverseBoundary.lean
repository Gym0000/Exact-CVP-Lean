import ExactCVP.ReleaseIntegerReversePath
import ExactCVP.ReleaseIntegerReverseTimeout
import ExactCVP.ReleaseIntegerReverseSupport

/-!
# Boundary tapes

These tests use the actual reservation and cap. They reason about the
address of a slot instead of evaluating a scan of billions of slots.
-/

namespace CVPRelease.IntegerReverse

open GDD.Sampling
open Scalar (Tape)
open ScalarBounds (ratBits tapeBound attempts indexBits coinBits count lower radius nearest)

theorem empty (w p : ℕ) (q : Fin 0 → ℚ) (c : Fin 0 → State 0 → ℚ) :
    tapeBits 0 w p = 0 ∧
    (∀ x, program w p q c x = fun _ => 0) ∧
    (Draw.uniform (Tape (tapeBits 0 w p))).map (program w p q c) = PMF.pure (fun _ => 0) := by
  have he : program w p q c = fun _ _ => 0 := Subsingleton.elim _ _
  rw [he]
  exact ⟨Nat.zero_mul _, fun _ => rfl, PMF.map_const _ _⟩

private theorem unpack_chunk {n s h b : ℕ} (fit : n * (s + h) ≤ b)
    (f : ℕ → Bool) (j : Fin n) :
    let start := j.val * (s + h)
    Scalar.unpack s h (Scalar.chunk (takeBits (n * (s + h)) (fun i : Fin b => f i.val)) j) =
      (Scalar.word (n := s) (fun t => f (start + t.val)),
       Scalar.word (n := h) (fun t => f (start + (s + t.val)))) := by
  rw [funext (takeBits_apply fit (fun i => f i.val))]
  rfl

/-- Exact offsets of the two words, for a tape supplied by a natural-number reader. -/
theorem roll_words {w p : ℕ} {q : ℚ} (hq : 0 < q) (hw : ratBits q ≤ w) (hp : 1 ≤ p)
    (a : ℚ) (f : ℕ → Bool) (j : Fin (attempts p)) :
    let s := indexBits q a p
    let h := coinBits p
    let start := j.val * (s + h)
    roll p q a (fun i : Fin (tapeBound w p) => f i.val) j =
      (Scalar.word (n := s) (fun t => f (start + t.val)),
       Scalar.word (n := h) (fun t => f (start + (s + t.val)))) := by
  exact unpack_chunk (s := indexBits q a p) (h := coinBits p)
    (ScalarBounds.tapeBits_le a hq hw hp) f j

/-- At an integral center the all-ones index is invalid in every slot. -/
theorem integer_ones {w p : ℕ} {q : ℚ} (hq : 0 < q) (hw : ratBits q ≤ w) (hp : 1 ≤ p)
    (z : ℤ) :
    let x : Tape (tapeBound w p) := fun _ => true
    (∀ j, attemptAt p q z x j = none) ∧ run p q z x = (attempts p, z) := by
  intro x
  have hf (j : Fin (attempts p)) : attemptAt p q z x j = none := by
    apply (rejected_iff ..).mpr
    left
    have he : count q z p < 2 ^ indexBits q z p := by
      rw [ScalarBounds.count_eq hq, ScalarBounds.indexBits_eq hq]
      exact Reverse.integer_excess _ _ _
    rw [← Scalar.word_true] at he
    rw [show roll p q z x j = _ from roll_words hq hw hp z (fun _ => true) j]
    exact Nat.le_of_lt_succ he
  have hm : nearest (z : ℚ) = z := by
    rw [ScalarBounds.nearest_eq, ScalarDomain.mode, ← Int.cast_neg, round_intCast, neg_neg]
  exact ⟨hf, (run_timeout hq _ _ hf).trans (congrArg (Prod.mk _) hm)⟩

/-- A valid first index can still fail with a zero coin word. At this
endpoint even the unreduced cutoff comparison alone forces exhaustion. -/
theorem zero_timeout :
    let x : Tape (tapeBound 1 1) := fun _ => false
    (∀ j, attemptAt 1 1 3 x j = none) ∧ run 1 1 3 x = (attempts 1, 3) := by
  intro x
  have hq : (0 : ℚ) < 1 := by decide
  have hw : ratBits 1 ≤ 1 := by decide
  have hf (j : Fin (attempts 1)) : attemptAt 1 1 3 x j = none := by
    apply (rejected_iff ..).mpr
    right
    rw [show roll 1 1 3 x j = _ from roll_words hq hw le_rfl 3 (fun _ => false) j]
    dsimp only
    rw [Scalar.word_false, ticket_cutoff _ _ _ _ (by decide)]
    exact Nat.zero_le _
  exact ⟨hf, (run_timeout hq _ _ hf).trans (congrArg (Prod.mk _) (by decide : nearest 3 = 3))⟩

private theorem negative_half : (-5 / 2 : ℚ) = ⟨-5, 2, by decide, by decide⟩ := by
  have h := Rat.num_div_den (⟨-5, 2, by decide, by decide⟩ : ℚ)
  change ((-5 : ℤ) : ℚ) / ((2 : ℕ) : ℚ) = _ at h
  push_cast at h
  exact h

/-- With the first bit zero and every other bit one, the first index
is 15 and the coin word is maximal. The negative half tie rounds down. -/
theorem first_accept :
    let x : Tape (tapeBound 1 1) := fun i => decide (0 < i.val)
    let j : Fin (attempts 1) := ⟨0, ScalarBounds.attempts_pos _⟩
    (roll 1 1 (-5/2) x j).2.val + 1 = 2 ^ coinBits 1 ∧
      attemptAt 1 1 (-5/2) x j = some (-3) ∧ run 1 1 (-5/2) x = (1, -3) := by
  intro x j
  have hq : (0 : ℚ) < 1 := by decide
  have hw : ratBits 1 ≤ 1 := by decide
  have hs : indexBits 1 (-5/2) 1 = 5 := by rw [negative_half]; decide
  have hr := roll_words hq hw le_rfl (-5/2) (fun n => decide (0 < n)) j
  have hi : (roll 1 1 (-5/2) x j).1.val = 15 := by
    rw [show roll 1 1 (-5/2) x j = _ from hr]
    simp only [j, Nat.zero_mul, Nat.zero_add]
    rw [hs]
    decide
  have hm : nearest (-5/2) = -3 := by rw [negative_half]; decide
  have ha : attemptAt 1 1 (-5/2) x j = some (-3) := by
    rw [← hm]
    apply attempt_mode_at hq
    · rw [hi, negative_half]
      decide
    · rw [hi, negative_half]
      decide
  refine ⟨?_, ha, run_success hq _ _ j _ (fun l hl => (Nat.not_lt_zero l.val hl).elim) ha⟩
  rw [show roll 1 1 (-5/2) x j = _ from hr]
  simp only [j, Nat.zero_mul, Nat.zero_add, hs,
    show ∀ n : ℕ, 0 < 5 + n from fun _ => by omega, decide_true]
  exact Scalar.word_true _

/-- A change in the drawn suffix shrinks both the count and the actual prefix. -/
theorem length_boundary :
    count 1 3 1 = 33 ∧ count 1 (-5/2) 1 = 32 ∧
    needed 1 1 (-5/2) + attempts 1 = needed 1 1 3 := by
  have hq : (0 : ℚ) < 1 := by decide
  rw [needed_eq hq, needed_eq hq, negative_half]
  decide

private theorem draw_of_run {b p n : ℕ} {q a : ℚ} {x : Tape b} {k : ℤ}
    (h : run p q a x = (n,k)) : draw p q a x = k :=
  congrArg Prod.snd h

private theorem pair_of_draws {w p : ℕ} {q : Fin 2 → ℚ} {c : Fin 2 → State 2 → ℚ}
    {x : Tape (tapeBits 2 w p)} {a b : ℤ}
    (h₀ : draw p (q 0) (c 0 (before 0 ![a,b])) (Scalar.chunk (n := 2) (w := tapeBound w p) x 0) = a)
    (h₁ : draw p (q 1) (c 1 (before 1 ![a,b])) (Scalar.chunk (n := 2) (w := tapeBound w p) x 1) = b) :
    program w p q c x = ![a,b] := by
  apply (program_eq_iff ..).mpr
  intro i
  fin_cases i
  · exact h₀.symm
  · exact h₁.symm

/-- All bits except the first are one. Coordinate 1 times out at 3.
Its value selects the shorter half-integral window at coordinate 0, whose
first proposal succeeds despite the maximal coin. -/
theorem adaptive_boundary :
    let x : Tape (tapeBits 2 1 1) := fun j => decide (0 < j.val)
    let c : Fin 2 → State 2 → ℚ := fun i z => if i = 0 ∧ z 1 = 3 then -5/2 else 3
    program 1 1 (fun _ => 1) c x = ![-3, 3] := by
  intro x c
  have h₀ : Scalar.chunk (n := 2) (w := tapeBound 1 1) x 0 = fun j => decide (0 < j.val) := by
    funext j
    simp [Scalar.chunk, x]
  have h₁ : Scalar.chunk (n := 2) (w := tapeBound 1 1) x 1 = fun _ => true := by
    have hb : 0 < tapeBound 1 1 := by decide
    funext j
    simp [Scalar.chunk, x, Nat.add_pos_left hb]
  apply pair_of_draws
  · rw [h₀, show c 0 (before 0 ![-3, 3]) = -5/2 from rfl]
    exact draw_of_run first_accept.2.2
  · rw [h₁, show c 1 (before 1 ![-3, 3]) = 3 from rfl]
    have h := draw_of_run (integer_ones (q := 1) (w := 1) (p := 1) (by decide) (by decide) le_rfl 3).2
    push_cast at h
    exact h

/-- Put the index 010000 (16) in slot `j` and all ones in each earlier
slot. At center 3 these earlier indices are invalid, and index 16 is modal. -/
private theorem success_at (j : Fin (attempts 1)) :
    ∃ x : Tape (tapeBound 1 1), run 1 1 3 x = (j.val + 1, 3) ∧ timedOut 1 1 3 x = false := by
  let s := indexBits 1 3 1
  let L := s + coinBits 1
  let f := fun t : ℕ => decide (t < j.val * L ∨ t = j.val * L + 1)
  let x := fun t : Fin (tapeBound 1 1) => f t.val
  have hq : (0 : ℚ) < 1 := by decide
  have hw : ratBits 1 ≤ 1 := by decide
  have hs : s = 6 := by decide
  have hi (l : Fin (attempts 1)) :
      (roll 1 1 3 x l).1.val = (Scalar.word (n := s) (fun t => f (l.val * L + t.val))).val :=
    congrArg (fun u => u.1.val) (roll_words hq hw le_rfl 3 f l)
  have hf (l : Fin (attempts 1)) (hl : l < j) : attemptAt 1 1 3 x l = none := by
    have he : (fun t : Fin s => f (l.val * L + t.val)) = fun _ => true := by
      funext t
      have hlt : l.val * L + t.val < j.val * L :=
        (Nat.add_lt_add_left (t.isLt.trans_le (Nat.le_add_right s (coinBits 1))) _).trans_le
          ((Nat.succ_mul l.val L) ▸ Nat.mul_le_mul_right L hl : l.val * L + L ≤ j.val * L)
      exact decide_eq_true (.inl hlt)
    apply (rejected_iff ..).mpr
    left
    rw [hi, he]
    have hh : count 1 3 1 < 2 ^ s := by decide
    rw [← Scalar.word_true] at hh
    exact Nat.le_of_lt_succ hh
  have ha : attemptAt 1 1 3 x j = some 3 := by
    have he : (fun t : Fin s => f (j.val * L + t.val)) = fun t => decide (t.val = 1) := by
      funext t
      simp [f]
    have hi' := hi j
    rw [he] at hi'
    have hv : (Scalar.word (n := s) (fun t => decide (t.val = 1))).val = 16 := by
      rw [hs]
      decide
    rw [hv] at hi'
    rw [← (by decide : nearest 3 = 3)]
    apply attempt_mode_at hq
    · rw [hi']
      decide
    · rw [hi']
      decide
  refine ⟨x, run_success hq _ _ j _ hf ha, Bool.eq_false_iff.mpr ?_⟩
  intro ht
  have he := (timedOut_iff hq _ _ _).mp ht j
  rw [ha] at he
  contradiction

/-- Neither count nor value alone, nor even their pair, detects timeout. -/
theorem last_slot_boundary :
    ∃ x y : Tape (tapeBound 1 1),
      run 1 1 3 x = (attempts 1, 3) ∧ run 1 1 3 y = (attempts 1, 3) ∧
      timedOut 1 1 3 x = false ∧ timedOut 1 1 3 y = true := by
  have hn := ScalarBounds.attempts_pos 1
  obtain ⟨x, hx, ht⟩ := success_at ⟨attempts 1 - 1, Nat.sub_lt hn (by decide)⟩
  rw [show (⟨attempts 1 - 1, Nat.sub_lt hn (by decide)⟩ : Fin (attempts 1)).val + 1 =
    attempts 1 from Nat.sub_add_cancel hn] at hx
  have hy := integer_ones (q := 1) (w := 1) (p := 1) (by decide) (by decide) le_rfl 3
  push_cast at hy
  exact ⟨x, fun _ => true, hx, hy.2, ht, (timedOut_iff (by decide : (0 : ℚ) < 1) 1 3 _).mpr hy.1⟩

/-- With squared width 1/40 at precision 1, the candidate 1 is legal
but its unreduced exponent hits the cutoff exactly. The finite and ideal
conditional laws then have different support at that integer. -/
theorem cutoff_boundary :
    let q : Fin 1 → ℚ := fun _ => 1 / 40
    let hq : ∀ i, 0 < q i := fun _ => by norm_num [q]
    let c : Fin 1 → State 1 → ℚ := fun _ _ => 0
    let v : State 1 := fun _ => 0
    ratBits (q 0) = 6 ∧ coinBits 1 = 40 ∧
      (1 : ℤ) ∈ scalarWindow (.shifted 0) (scalarCeilWidth (q 0)) (scalarBudgetT (1 / 2 ^ 1)) ∧
      ScalarBounds.exponentNum (q 0) 0 1 = (coinBits 1 : ℤ) * ScalarBounds.exponentDen (q 0) 0 ∧
      (1 : ℤ) ∉ (kernel 1 q c 0 v).support ∧ (1 : ℤ) ∈ (idealKernel q c hq 0 v).support := by
  intro q hq c v
  have e : q 0 = ⟨1, 40, by decide, by decide⟩ := by
    have h := Rat.num_div_den (⟨1, 40, by decide, by decide⟩ : ℚ)
    change ((1 : ℤ) : ℚ) / ((40 : ℕ) : ℚ) = _ at h
    push_cast at h
    exact h
  have cut : ScalarBounds.exponentNum (q 0) 0 1 =
      (coinBits 1 : ℤ) * ScalarBounds.exponentDen (q 0) 0 := by rw [e]; decide
  refine ⟨by rw [e]; decide, by decide, ?_, cut, ?_, ?_⟩
  · apply ScalarBounds.decode_mem (i := 17) (hq 0)
    rw [e]
    decide
  · intro hk
    have ht := ((kernel_support hq 1 c 0 v 1).mp hk).2
    exact ht.ne' (ticket_cutoff _ _ _ _ cut.ge)
  · rw [PMF.mem_support_iff, Reverse.idealKernel, scalarPMF_apply]
    exact (ENNReal.ofReal_pos.mpr (div_pos (scalarWeight_pos _ _ _) (scalarTheta_pos
      (Real.sqrt_pos.mpr (by exact_mod_cast hq 0)) _))).ne'

#print axioms unpack_chunk
#print axioms roll_words
#print axioms negative_half
#print axioms draw_of_run
#print axioms pair_of_draws
#print axioms success_at

end CVPRelease.IntegerReverse
