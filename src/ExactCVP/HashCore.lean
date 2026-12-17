import ExactCVP.Base
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

namespace HashRAM

/-- Scratch registers below the exclusive upper bound, plus the compiler's control word. -/
def work (top : ℕ) : Finset ℕ := Finset.Ico 20 top ∪ {256}

theorem in_work {top d : ℕ} : d ∈ work top ↔ (20 ≤ d ∧ d < top) ∨ d = 256 := by
  simp [work, or_comm]

theorem ctrl_work (top : ℕ) : ctl ∈ work top :=
  in_work.mpr (Or.inr rfl)

theorem ctl_eq : ctl = 256 := rfl

theorem work_mono {a b : ℕ} (h : a ≤ b) : work a ⊆ work b := by
  intro i hi
  rw [in_work] at hi ⊢
  omega

theorem work_temps {a : ℕ} (h : a ≤ 200) : work a ⊆ temps := by
  intro i hi
  rw [in_work] at hi
  rw [mem_temps]
  omega

/-- After simplifying an instruction, a word can be bounded either by its
magnitude in the address window or by the data width. Here even the partial
keys fit in the address window, so no extra width hypothesis is needed. -/
theorem operandBound {w : Window} {i : ℕ} (fit : i ≤ w.hi ∨ addressBits i ≤ w.width) :
    addressBits i ≤ (w.env 0).width := by
  rcases fit with h | h
  · exact address_word h
  · exact data_word (z := (i : ℤ)) h

theorem indexNat (p i : ℕ) : ((p : ℤ) + (i : ℤ)).toNat = p+i := by omega

theorem tag_sub (b : Bool) : tag b - 1 = (b.toNat : ℤ) := by
  cases b <;> rfl

theorem tag_bounds (b : Bool) : 1 ≤ tag b ∧ tag b ≤ 2 := by
  cases b <;> decide

theorem bool_bounds (b : Bool) : (b.toNat : ℤ) ≤ 1 := by
  cases b <;> decide

/-- Forward iteration with a physical countdown guard. The round may read all
cells outside the loop's write set using the supplied frame from loop entry. -/
theorem forward {w : Window} {m : Memory} {r : Fin 256} {n ticks : ℕ}
    {body : Text} {E : Finset ℕ} {I : ℕ → Memory → Prop}
    (room : ctl < w.hi) (ctrl : ctl ∈ E) (hi : n ≤ w.hi)
    (init : I 0 m)
    (counter : ∀ i s, I i s → s r.val = ((n-i : ℕ) : ℤ))
    (stable : ∀ i s, I i s → I i (s.update ctl 1))
    (round : ∀ i : Fin n, ∀ s, SameOutside E m s → I i.val s →
      Runs w body s ticks E (I (i.val+1))) :
    Runs w (.whilePos r body) m (n*(ticks+3)+3) E (I n) := by
  let J := fun j s => j ≤ n ∧ SameOutside E m s ∧ I (n-j) s
  have start : J n m := ⟨le_rfl, SameOutside.refl E m, by simpa using init⟩
  have reg : ∀ j s, J j s → s r.val = (j : ℤ) := by
    rintro j s ⟨hj, _, inv⟩
    rw [counter _ _ inv, Nat.sub_sub_self hj]
  have keep : ∀ j s, J j s → J j (s.update ctl 1) := by
    rintro j s ⟨hj, fr, inv⟩
    exact ⟨hj, fr.update ctrl 1, stable _ _ inv⟩
  have step : ∀ j s, j < n → J (j+1) s → Runs w body s ticks E (J j) := by
    rintro j s hj ⟨_, fr, inv⟩
    apply (round ⟨n-(j+1), by omega⟩ s fr inv).result
    intro z f h
    exact ⟨hj.le, fr.trans f, by
      change I (n-(j+1)+1) z at h
      rwa [show n-(j+1)+1 = n-j by omega] at h⟩
  exact (Runs.countdown room ctrl hi start reg keep step).result
    (fun _ _ h => h.2.2)

/-- Ordinary bit vectors at a known address, in the tagged input encoding. -/
def bitsAt {n : ℕ} (m : Memory) (p : ℕ) (x : Fin n → Bool) : Prop :=
  ∀ j, m (p+j.val) = tag (x j)

theorem bitsAt_frame {n p : ℕ} {x : Fin n → Bool} {m z : Memory}
    {E : Finset ℕ} (hx : bitsAt m p x) (fr : SameOutside E m z)
    (away : ∀ i : Fin n, p+i.val ∉ E) : bitsAt z p x :=
  fun i => (fr _ (away i)).trans (hx i)

theorem ofFn_bits {n p : ℕ} {x : Fin n → Bool} {m : Memory}
    (h : Tagged m p (List.ofFn x)) : bitsAt m p x := by
  intro j
  have hj : j.val < (List.ofFn x).length := by simp
  simpa [List.get_eq_getElem] using h ⟨j, hj⟩

theorem split_tagged {p : ℕ} {m : Memory} {ys zs : List Bool}
    (h : Tagged m p (ys ++ zs)) : Tagged m p ys ∧ Tagged m (p+ys.length) zs := by
  constructor
  · intro j
    have hj : j.val < (ys ++ zs).length := by simp; omega
    simpa [List.get_eq_getElem, List.getElem_append_left j.isLt] using h ⟨j, hj⟩
  · intro j
    have hj : ys.length + j.val < (ys ++ zs).length := by simp
    simpa [List.get_eq_getElem, List.getElem_append_right, Nat.add_assoc] using
      h ⟨ys.length + j.val, hj⟩

theorem flat_bits {k n p : ℕ} {a : Fin k → Fin n → Bool} {m : Memory}
    (h : Tagged m p (flat a)) (i : Fin k) : bitsAt m (p+i.val*n) (a i) := by
  induction k generalizing p with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [flat, List.ofFn_succ, List.flatten_cons] at h
    obtain ⟨first, rest⟩ := split_tagged h
    rw [List.length_ofFn] at rest
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using ofFn_bits first
    · have tail := ih (a := fun t => a t.succ) rest j
      simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_comm n] using tail

/-- Unreduced prefix sum. Only its residue is kept in the physical accumulator. -/
def partialDot {n : ℕ} (a x : Fin n → Bool) (i : ℕ) : ℕ :=
  ∑ j : Fin n, if j.val < i then (a j).toNat * (x j).toNat else 0

theorem partial_zero {n : ℕ} (a x : Fin n → Bool) : partialDot a x 0 = 0 := by
  simp [partialDot]

theorem partial_succ {n : ℕ} (a x : Fin n → Bool) (i : Fin n) :
    partialDot a x (i.val+1) = partialDot a x i.val + (a i).toNat * (x i).toNat := by
  let f := fun j => (a j).toNat * (x j).toNat
  have split (j : Fin n) : (if j.val < i.val+1 then f j else 0) =
      (if j.val < i.val then f j else 0) + (if i = j then f j else 0) := by
    by_cases h : i = j
    · subst j
      simp
    · have ne : i.val ≠ j.val := fun h' => h (Fin.ext h')
      simp only [h, ↓reduceIte, add_zero, show j.val < i.val+1 ↔ j.val < i.val by omega]
  change (∑ j, if j.val < i.val+1 then f j else 0) = (∑ j, if j.val < i.val then f j else 0) + f i
  simp_rw [split]
  rw [Finset.sum_add_distrib]
  simp

theorem partial_full {n : ℕ} (a x : Fin n → Bool) :
    partialDot a x n % 2 = (dot a x).toNat := by
  have eq : partialDot a x n = ∑ j, (a j).toNat * (x j).toNat := by
    simp [partialDot]
  unfold dot
  rw [← eq]
  by_cases h : partialDot a x n % 2 = 1
  · simp [h]
  · have hz : partialDot a x n % 2 = 0 := by omega
    simp [hz]

end HashRAM
end Pilot.B
