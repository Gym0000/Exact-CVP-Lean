import ExactCVP.ReleaseForestArgsRun

/-!
# Live buffers at the handoff

A vector occupies one word per coordinate. The count is a count of occurrences,
so a zero-dimensional row still contributes one to the count. Allocation is
exclusive at the upper endpoint. Neither the unused capacity nor the workspace
beginning there is required to hold zeros.
-/

namespace CVPRelease.ForestArgs

open LinftySVP.Algorithm (bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open LinftySVP.Algorithm (Program State run run_add space WellFormed step run_support_extend)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open CVP.IntegerAveraging (Vec)

namespace Args

variable (x : Args)

def matrixCells := 15*x.d*x.tail
def markBase := x.frontier + x.matrixCells
def markEnd := x.markBase + x.arrivals*x.l

theorem front_le : x.f ≤ x.frontier := Nat.le_add_right ..

theorem matrix_le : x.frontier ≤ x.markBase := Nat.le_add_right ..

theorem marks_le : x.markBase ≤ x.markEnd := Nat.le_add_right ..

theorem arrivals_pos : 0 < x.arrivals := by rw [x.arrivals_eq]; positivity

theorem cap_pos : 0 < x.cap := by rw [x.cap_eq]; positivity

theorem frontier_eq_base : x.frontier = x.f ↔ x.l = 0 := by
  have ha := x.reps_pos.ne'
  have hb := x.cap_pos.ne'
  simp [frontier, slots, ha, hb]

/-- The incoming area, reservation, matrix and complete batch of marks are
consecutive disjoint intervals, including the cases of empty intervals. -/
theorem layout (start len : ℕ) (prior : start+len ≤ x.f) :
    apart start len x.f (x.slots*x.l) ∧
    apart x.f (x.slots*x.l) x.frontier x.matrixCells ∧
    apart x.f (x.slots*x.l) x.markBase (x.arrivals*x.l) ∧
    apart x.frontier x.matrixCells x.markBase (x.arrivals*x.l) :=
  ⟨Or.inl prior, Or.inl le_rfl, Or.inl x.matrix_le, Or.inl le_rfl⟩

/-- The layout past the returned frontier is available to a subsequent
generator. This code has allocated only the concatenation area. -/
theorem markEnd_bits : x.markEnd.size ≤ x.width := by
  have hm : x.matrixCells.size ≤ 2*x.scale := by
    apply (ScalarBounds.size_mul
      (ScalarBounds.size_mul (show (15:ℕ).size ≤ 4 by decide) (Setup.size_self x.d))
      (Setup.size_self x.tail)).trans
    unfold scale tail
    omega
  have hh : x.markBase.size ≤ 24*x.scale+2 :=
    ScalarBounds.size_add x.frontier_bits (hm.trans (by omega))
  have hw : (x.arrivals*x.l).size ≤ 5*x.scale :=
    (ScalarBounds.size_mul x.arrivals_bits (Setup.size_self x.l)).trans (by unfold scale; omega)
  exact (ScalarBounds.size_add hh (hw.trans (by omega))).trans (by unfold width scale; omega)

theorem slot_address {row : ℕ} (hr : row < x.slots) (c : Fin x.l) :
    x.f ≤ x.f + row*x.l + c.val ∧ x.f + row*x.l + c.val < x.frontier := by
  have h := Nat.mul_le_mul_right x.l hr
  rw [Nat.succ_mul] at h
  unfold frontier
  omega

theorem matrix_address {row : ℕ} (hr : row < 15*x.d) (c : Fin x.tail) :
    x.frontier ≤ x.frontier + row*x.tail + c.val ∧
    x.frontier + row*x.tail + c.val < x.markBase := by
  have h := Nat.mul_le_mul_right x.tail hr
  rw [Nat.succ_mul] at h
  unfold markBase matrixCells
  omega

theorem mark_address {row : ℕ} (hr : row < x.arrivals) (c : Fin x.l) :
    x.markBase ≤ x.markBase + row*x.l + c.val ∧ x.markBase + row*x.l + c.val < x.markEnd := by
  have h := Nat.mul_le_mul_right x.l hr
  rw [Nat.succ_mul] at h
  unfold markEnd
  omega

end Args

variable {x : Args} {m u old : Mem} {l r : ℕ}

/-- The heap representation retains order and duplicates. -/
def rowWords {l : ℕ} (xs : List (Vec l)) := xs.flatMap List.ofFn

theorem rowWords_length (xs : List (Vec l)) : (rowWords xs).length = xs.length*l := by
  induction xs with
  | nil => simp [rowWords]
  | cons y ys ih =>
    simp only [rowWords, List.flatMap_cons, List.length_append, List.length_ofFn,
      List.length_cons, Nat.succ_mul] at *
    omega

theorem rowWords_append (xs ys : List (Vec l)) :
    rowWords (xs ++ ys) = rowWords xs ++ rowWords ys := List.flatMap_append

private theorem words_join {p : ℕ} {xs ys : List ℤ} (left : WordsAt m p xs)
    (right : WordsAt m (p+xs.length) ys) : WordsAt m p (xs ++ ys) := by
  induction xs generalizing p with
  | nil => simpa using right
  | cons a xs ih =>
    obtain ⟨ha, tail⟩ := wordsAt_cons.mp left
    rw [List.cons_append, wordsAt_cons]
    refine ⟨ha, ih tail ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm 1] using right

theorem rowWords_get {p : ℕ} {xs : List (Vec l)} (h : WordsAt m p (rowWords xs))
    (i : ℕ) (hi : i < xs.length) (c : Fin l) :
    m (p+i*l+c.val) = xs[i] c := by
  induction xs generalizing i p with
  | nil => simp at hi
  | cons y ys ih =>
    rw [rowWords, List.flatMap_cons] at h
    cases i with
    | zero =>
      have hc : c.val < (List.ofFn y).length := by simp
      have hit := wordsAt_get h c.val (by rw [List.length_append]; omega)
      simpa [List.getElem_append_left hc] using hit
    | succ i =>
      have tail : WordsAt m (p+l) (rowWords ys) := by
        intro j
        have hit := wordsAt_get h ((List.ofFn y).length+j.val)
          (by rw [List.length_append]; exact Nat.add_lt_add_left j.isLt _)
        rw [List.getElem_append_right (Nat.le_add_right ..)] at hit
        simp only [Nat.add_sub_cancel_left, List.length_ofFn, ← Nat.add_assoc] at hit
        exact hit
      rw [List.getElem_cons_succ, Nat.succ_mul, Nat.add_comm (i*l), ← Nat.add_assoc]
      exact ih tail i (Nat.lt_of_succ_lt_succ hi)

def Prior (x : Args) (old m : Mem) : Prop :=
  ∀ i, 256 < i → i < x.f → m i = old i

/-- The count in 117 is independent of the number of stored words. The
repetition counter in 119 pays for at most one full cap per remaining tree. -/
structure Concat (x : Args) (old : Mem) (xs : List (Vec x.l)) (r : ℕ) (m : Mem) : Prop where
  used : m 117 = xs.length
  base : m 118 = x.f
  remaining : m 119 = r
  room : xs.length + r*x.cap ≤ x.slots
  rows : WordsAt m x.f (rowWords xs)
  prior : Prior x old m

/-- All caller-visible data immediately after the return. -/
structure Handoff (x : Args) (old m : Mem) : Prop extends Live x m where
  valid : x.Valid
  high : 256 < x.f
  frame : SameOutside writes old m
  initial : Concat x old [] x.reps m

theorem handoff (v : x.Valid) (hf : 256 < x.f) (a : Live x m)
    (fr : SameOutside writes old m) : Handoff x old m :=
  ⟨a, v, hf, fr, ⟨a.used, a.base, a.remaining, by simp [Args.slots], wordsAt_nil m x.f,
    fun i hi _ => high_frame fr i hi⟩⟩

theorem handoff_runs {W : Window} (room : Room x W) (v : x.Valid) (hf : 256 < x.f)
    (a : Input x m) : Runs W text m (ticks x) writes (Handoff x m) :=
  (runs room v a).result (fun _ fr live => handoff v hf live fr)

theorem Returned.handoff {P : Program} {s z : State} (h : Returned P s x z)
    (v : x.Valid) (hf : 256 < x.f) : Handoff x s.mem z.mem :=
  ForestArgs.handoff v hf h.result h.frame

namespace Concat

variable {xs ys : List (Vec x.l)}

theorem cursor (h : Concat x old xs r m) :
    (m 118).toNat + (m 117).toNat*x.l = x.f + (rowWords xs).length := by
  simp [h.base, h.used, rowWords_length]

theorem fits (h : Concat x old xs r m) :
    x.f + (rowWords xs).length + r*x.cap*x.l ≤ x.frontier := by
  rw [rowWords_length, Nat.add_assoc, ← Nat.add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h.room) _

theorem next_fits (h : Concat x old xs (r+1) m) (bound : ys.length ≤ x.cap) :
    x.f + (rowWords xs).length + (rowWords ys).length + r*x.cap*x.l ≤ x.frontier := by
  have cap := h.fits
  rw [Nat.succ_mul, Nat.add_mul] at cap
  have le := Nat.mul_le_mul_right x.l bound
  rw [rowWords_length ys]
  omega

/-- An arbitrary generator confined above the frontier preserves the
concatenated rows and all earlier high words. Scratch may be reused. -/
theorem retain (h : Concat x old xs r m) (hf : 256 < x.f)
    (low : ∀ i, 256 < i → i < x.frontier → u i = m i)
    (regs : ∀ i, 117 ≤ i → i ≤ 119 → u i = m i) :
    Concat x old xs r u := by
  have fits := h.fits
  refine ⟨(regs 117 le_rfl (by decide)).trans h.used, (regs 118 (by decide) (by decide)).trans h.base,
    (regs 119 (by decide) le_rfl).trans h.remaining, h.room, ?_, ?_⟩
  · intro j
    exact (low _ (by omega) (by omega)).trans (h.rows j)
  · intro i hi hi'
    exact (low _ hi (hi'.trans_le x.front_le)).trans (h.prior i hi hi')

/-- Concatenation needs no initialization of the unused suffix. The next
writer supplies just its new rows and the updated counts. -/
theorem append (h : Concat x old xs (r+1) m) (hf : 256 < x.f) (bound : ys.length ≤ x.cap)
    (keep : ∀ i, 256 < i → i < x.f + (rowWords xs).length → u i = m i)
    (fresh : WordsAt u (x.f + (rowWords xs).length) (rowWords ys))
    (used : u 117 = ((xs.length + ys.length : ℕ) : ℤ)) (base : u 118 = x.f)
    (pending : u 119 = r) : Concat x old (xs ++ ys) r u := by
  have cap := h.room
  rw [Nat.succ_mul] at cap
  refine ⟨by rwa [List.length_append], base, pending, by rw [List.length_append]; omega, ?_, ?_⟩
  · rw [rowWords_append]
    exact words_join (fun j => (keep _ (by omega) (by omega)).trans (h.rows j)) fresh
  · intro i hi hi'
    exact (keep i hi (by omega)).trans (h.prior i hi hi')

end Concat

end CVPRelease.ForestArgs
