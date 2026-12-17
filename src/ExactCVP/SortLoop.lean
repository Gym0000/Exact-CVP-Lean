import ExactCVP.SortCode
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

/-- All control and arithmetic operands of the sort are nonnegative and
    bounded by the address window, including intermediate prefix sums. -/
theorem sortWord {w : Window} {z : ℤ} (lo : 0 ≤ z) (hi : z ≤ (w.hi : ℤ)) :
    bits z ≤ (w.env 0).width := by
  have h := address_word (w := w) (i := z.toNat) (by omega)
  rwa [Int.toNat_of_nonneg lo] at h

def SortRegs (m : Memory) (j acc : ℕ) : Prop :=
  m 22 = (j : ℤ) ∧ m 21 = 1 ∧ m 20 = (acc : ℤ)

theorem sortInit_run {w : Window} {m : Memory} {r : Fin 256} {n : ℕ}
    (room : 256 < w.hi) (reg : 200 ≤ r.val) (hi : n ≤ w.hi) (input : m r.val = (n : ℤ)) :
    Runs w (sortInit r) m 3 temps (fun z => SortRegs z n 0) := by
  have n20 : r.val ≠ 20 := by omega
  have n21 : r.val ≠ 21 := by omega
  have wn : addressBits n ≤ (w.env 0).width := address_word hi
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  unfold sortInit
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, n20, n21, input, wn, w1, w0]
    omega
  · simp [writesIn, Named.Op.lower, Op.writeAddress]
  · simp [SortRegs, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, n20, n21, input]

/-- The heap invariant is indexed by the remaining count. Keep a frame from
    the entry memory so each body can read the input pointers and source. -/
theorem sortLoop_run {w : Window} {m : Memory} {r : Fin 256} {n t : ℕ}
    {ops : Ops} {E : Finset ℕ}
    (room : 256 < w.hi) (reg : 200 ≤ r.val) (hi : n ≤ w.hi) (input : m r.val = (n : ℤ))
    (sub : temps ⊆ E) (acc : ℕ → ℕ) (zero : acc n = 0)
    (I : ℕ → Memory → Prop) (init : I n m)
    (keep : ∀ j {s z}, SameOutside temps s z → I j s → I j z)
    (step : ∀ j s, j < n → SameOutside E m s → SortRegs s (j+1) (acc (j+1)) →
      I (j+1) s → Runs w (block ops) s t E (fun z => SortRegs z j (acc j) ∧ I j z)) :
    Runs w (sortLoop r ops) m (3 + (n*(t+3)+3)) E (I 0) := by
  let J (j : ℕ) (s : Memory) := SameOutside E m s ∧ SortRegs s j (acc j) ∧ I j s
  have start : Runs w (sortInit r) m 3 E (J n) :=
    (sortInit_run room reg hi input).mono sub le_rfl
      (fun _ fr regs => ⟨fr.mono sub, by rw [zero]; exact regs, keep n fr init⟩)
  apply start.seq_same
  intro s _ hs
  have stable : ∀ j v, J j v → J j (v.update ctl 1) := by
    rintro j v ⟨fr, regs, inv⟩
    have touch := (SameOutside.refl temps v).update ctl_mem_temps (1 : ℤ)
    refine ⟨fr.update (sub ctl_mem_temps) 1, ?_, keep j touch inv⟩
    simpa [SortRegs, Finsupp.update_apply, show ctl = 256 from rfl] using regs
  have round : ∀ j v, j < n → J (j+1) v → Runs w (block ops) v t E (J j) := by
    rintro j v hj ⟨fr, regs, inv⟩
    exact (step j v hj fr regs inv).result (fun _ fr' h => ⟨fr.trans fr', h⟩)
  exact (Runs.countdown (r := r[22]) (I := J) room (sub ctl_mem_temps) hi hs
    (fun _ _ h => h.2.1.1) stable round).result (fun _ _ h => h.2.2)

theorem sortKeepReg {p n a : ℕ} {m z : Memory} (fr : SameOutside (temps ∪ rg p n) m z)
    (high : 256 < p) (lo : 200 ≤ a) (hi : a < 256) : z a = m a := by
  apply fr
  simp only [Finset.mem_union, mem_temps, mem_rg]
  omega

theorem sortKeepKeys {u src p n : ℕ} {f : Fin u → ℕ} {m z : Memory}
    (fr : SameOutside (temps ∪ rg p n) m z) (high : 257 < src) (sep : src+u ≤ p)
    (keys : KeysAt m src f) : KeysAt z src f := by
  intro i
  refine (fr _ ?_).trans (keys i)
  simp only [Finset.mem_union, mem_temps, mem_rg]
  omega

theorem sortHeap {m z : Memory} {a : ℕ} (fr : SameOutside temps m z)
    (hi : 256 < a) : z a = m a := fr a (by simp only [mem_temps]; omega)

theorem sortSingle {a p n : ℕ} (lo : p ≤ a) (hi : a < p+n) :
    temps ∪ {a} ⊆ temps ∪ rg p n :=
  Finset.union_subset_union (Finset.Subset.refl _) (Finset.singleton_subset_iff.mpr
    (mem_rg.mpr ⟨lo, hi⟩))

theorem sortOther {m z : Memory} {a b : ℕ} (fr : SameOutside (temps ∪ {a}) m z)
    (hi : 256 < b) (ne : b ≠ a) : z b = m b := by
  apply fr
  simp only [Finset.mem_union, mem_temps, Finset.mem_singleton]
  omega

end Pilot.B
