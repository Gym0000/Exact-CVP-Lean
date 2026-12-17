import ExactCVP.ReleaseCorrPassObserve

/-! # Entry witnesses over arbitrary old sparse memory

Only test witnesses use this construction. It is not a preprocessing
step of the linked image.
-/

namespace CVPRelease.CorrPass

open LinftySVP.Algorithm (Memory State Program)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib (WordsAt rg)
open RSA.RAM.Lib.Compose (mem_rg wordsAt_nil wordsAt_cons)
open Spec (Basis Coeff)
open Correction (count)
open CorrInit (Config Ordered)
open CorrBatch (Buffers Rows)

variable {m n a q e : ℕ} {p : Config} {P : Program}

/-- Specify a finite sequence of input words and leave every other word arbitrary. -/
private theorem supply (old : Memory) (a : ℕ) (xs : List ℤ) :
    ∃ u, WordsAt u a xs ∧ SameOutside (rg a xs.length) old u := by
  induction xs generalizing a with
  | nil => exact ⟨old, wordsAt_nil old a, SameOutside.refl _ old⟩
  | cons x xs ih =>
    obtain ⟨u, data, other⟩ := ih (a+1)
    refine ⟨u.update a x, wordsAt_cons.mpr ⟨by simp, ?_⟩, ?_⟩
    · intro i
      rw [Finsupp.update_apply, ite_eq_right (by omega)]
      exact data i
    · intro i hi
      rw [mem_rg, List.length_cons] at hi
      rw [Finsupp.update_apply, ite_eq_right (by omega)]
      exact other _ (by rw [mem_rg]; omega)

/-- In particular the entire score/descriptor/point arena, the reserved
row, the old destination, register 11 and the control word can all be dirty. -/
def Unspecified (p : Config) (K n a rows : ℕ) (old u : Memory) : Prop :=
  ∀ i, (i < 100 ∨ 111 ≤ i) → (i < a ∨ a+rows*n ≤ i) →
    (i < p.cp (K+1) n+n ∨ (p.up n ≤ i ∧ i < p.moveBase) ∨ p.moveBase+K*n ≤ i) →
    u i = old i

theorem exists_entry (B : Basis m n) (t : Fin m → ℚ) (us R : List (Coeff n))
    (order : Ordered p m n (count us)) (buf : Buffers p.base a q R.length n) (old : Memory) :
    ∃ u, Entry p B t us R a q u ∧ Unspecified p us.length n a R.length old u := by
  obtain ⟨v, tab, other⟩ := supply old a (CorrInit.moveWords R)
  rw [CorrInit.moveWords_length] at other
  obtain ⟨w, regs, keep⟩ := supply v 108 [↑a, ↑R.length, ↑q]
  simp only [wordsAt_cons, Nat.reduceAdd, wordsAt_nil, and_true] at regs
  change SameOutside (rg 108 3) v w at keep
  let cp := p.cp (count us) n
  obtain ⟨u, entry, prior⟩ := CorrInit.exists_entry (us := us) order B t
    (fun i => w (cp+i.val)) w
  have bound : p.base ≤ cp := by
    unfold cp Config.cp Config.coeff Config.desc
    omega
  have before (i : ℕ) (bank : i < 100 ∨ 108 ≤ i) (low : i < cp) : u i = w i :=
    prior _ bank (.inl low)
  have lo := order.high
  have src := buf.input
  have stop := buf.inputEnd
  refine ⟨u, ⟨entry.raw, ⟨(before 108 (.inr le_rfl) (by omega)).trans regs.1,
    (before 109 (.inr (by decide)) (by omega)).trans regs.2.1,
    (before 110 (.inr (by decide)) (by omega)).trans regs.2.2⟩, buf, ?_⟩, ?_⟩
  · have data : Rows v a R := CorrInit.moves_iff.mp tab
    exact data.keep fun i _ _ => (before _ (.inr (by omega)) (by omega)).trans
      (keep _ (by rw [mem_rg]; omega))
  · intro i bank root outside
    change i < cp+n ∨ _ at outside
    have same : u i = w i := by
      by_cases atPoint : cp ≤ i ∧ i < cp+n
      · let j : Fin n := ⟨i-cp, by omega⟩
        have eq : cp+j.val = i := Nat.add_sub_of_le atPoint.1
        rw [← eq]
        exact entry.data.current j
      · apply prior _ (by omega)
        change i < cp ∨ _
        omega
    exact same.trans ((keep _ (by rw [mem_rg]; omega)).trans (other _ (by rw [mem_rg]; omega)))

/-- Every old memory and both incoming clocks are allowed at any valid
placement. The ordering hypothesis is only used for this existence test. -/
theorem dirty_pass (place : At P e (program e))
    (B : Basis m n) (t : Fin m → ℚ) (us R : List (Coeff n))
    (order : Ordered p m n (count us)) (buf : Buffers p.base a q R.length n)
    (old : Memory) (clock peak : ℕ) :
    ∃ s y v z k, s.pc = e ∧ s.time = clock ∧ s.peak = peak ∧
      Unspecified p us.length n a R.length old s.mem ∧ Execution p B t us R a q P s y v z k := by
  obtain ⟨u, h, prior⟩ := exists_entry B t us R order buf old
  let s : State := ⟨e, u, false, clock, peak⟩
  obtain ⟨y, v, z, k, path⟩ := run_pass (s := s) place rfl h
  exact ⟨s, y, v, z, k, rfl, rfl, rfl, prior, path⟩

#print axioms exists_entry
#print axioms dirty_pass

end CVPRelease.CorrPass
