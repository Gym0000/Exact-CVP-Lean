import ExactCVP.ReleaseExpLoopPlacement

/-!
# Sparse space of the eight writable cells

A cell is either still the caller's word, however large it may be, or a
bounded replacement in the write set. This counts all initial dirty data
and the output without assuming any initialization or a bound on the
caller's other words.
-/

namespace CVPRelease.ExpLoop

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.Machine.Primitives
open Series

/-- Restoring the entry value at one changed address reduces the number
of possible replacements by one. Each replacement pays for its address,
its magnitude and a sign bit. -/
theorem space_changes {m n : Memory} {d : ℕ} (E : Finset ℕ)
    (small : ∀ a, n a = m a ∨ a ∈ E ∧ addressBits a ≤ 9 ∧ bits (n a) ≤ d) :
    space n ≤ space m + E.card * (d + 10) := by
  induction E using Finset.induction_on generalizing n with
  | empty =>
    have eq : n = m := by ext a; simpa using small a
    simp [eq]
  | @insert a E ha ih =>
    have less : space (n.update a (m a)) ≤ space m + E.card * (d + 10) := by
      apply ih
      intro i
      by_cases eq : i = a
      · simp [eq]
      simpa [Finsupp.update_apply, eq] using small i
    rw [Finset.card_insert_of_notMem ha, Nat.succ_mul]
    rcases small a with same | ⟨_, addr, word⟩
    · rw [← same, Finsupp.update_self] at less
      omega
    · have add := space_update_le (n.update a (m a)) a (n a)
      rw [Finsupp.update_idem, Finsupp.update_self] at add
      omega

theorem writes_card : writes.card = 8 := by
  rw [writes, Finset.card_insert_of_notMem (by simp)]
  simp [RSA.RAM.Lib.rg]

/-- A uniform bound on the actual peak, retaining the pre-existing peak. -/
def peakBound (entry : State) (d : ℕ) :=
  max entry.peak (space entry.mem + 8 * (d + 10))

structure Budget (entry : State) (d : ℕ) (s : State) : Prop where
  small : ∀ a, s.mem a = entry.mem a ∨ a ∈ writes ∧ bits (s.mem a) ≤ d
  peak : s.peak ≤ peakBound entry d

variable {entry s z : State} {d : ℕ} {P : Program}

theorem Budget.start (entry : State) (d : ℕ) : Budget entry d entry :=
  ⟨fun _ => Or.inl rfl, le_max_left ..⟩

theorem space_small {m : Memory}
    (small : ∀ a, m a = entry.mem a ∨ a ∈ writes ∧ bits (m a) ≤ d) :
    space m ≤ peakBound entry d := by
  apply le_trans _ (le_max_right ..)
  rw [← writes_card]
  apply space_changes
  intro a
  rcases small a with same | ⟨hit, word⟩
  · exact Or.inl same
  · refine Or.inr ⟨hit, ?_, word⟩
    rw [mem_writes] at hit
    exact Nat.size_le_size (show a ≤ 256 by omega)

theorem Budget.advance (q : Budget entry d s) {m : Memory} {a : ℕ}
    (inside : a ∈ writes) (word : bits (m a) ≤ d) (kept : ∀ i, i ≠ a → m i = s.mem i)
    (cost pc : ℕ) : Budget entry d (s.advance cost pc m false) := by
  have small : ∀ i, m i = entry.mem i ∨ i ∈ writes ∧ bits (m i) ≤ d := by
    intro i
    by_cases eq : i = a
    · exact eq.symm ▸ Or.inr ⟨inside, word⟩
    rw [kept i eq]
    exact q.small i
  exact ⟨small, max_le q.peak (space_small small)⟩

theorem Budget.test (q : Budget entry d s) (r target : ℕ) :
    Budget entry d (testState r target s) :=
  ⟨q.small, max_le q.peak (space_small q.small)⟩

theorem Budget.jump (q : Budget entry d s) (one : 1 ≤ d) (target : ℕ) :
    Budget entry d (transfer ctl target s) := by
  have c : ctl ∈ writes := by simp [show ctl = 256 from rfl]
  have next : Budget entry d (constState s ctl 1) := by
    apply q.advance (m := s.mem.update ctl 1) c
    · simp only [Finsupp.update_apply, ite_true]
      exact one
    · intro i hi
      simp [Finsupp.update_apply, hi]
  exact next.test ctl target

/-- Check the word produced by each instruction at its actual input memory. -/
def SmallBlock (d : ℕ) : Ops → Memory → Prop
  | [], _ => True
  | op :: ops, m =>
    let o := op.lower bank 0
    let next := o.eval m false
    o.writeAddress m ∈ writes ∧ bits (next (o.writeAddress m)) ≤ d ∧ SmallBlock d ops next

theorem Budget.block_run {ops : Ops} (q : Budget entry d s) (ok : SmallBlock d ops s.mem)
    (clean : coinFree (lowered (block ops)) = true) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered (block ops)) s.pc))
    (path : run P ops.length s = PMF.pure z) : Budget entry d z := by
  induction ops generalizing s with
  | nil => exact (show s = z from same_state path) ▸ q
  | cons op ops ih =>
    obtain ⟨rest, tail, next⟩ := block_tail clean live code path
    refine ih ?_ ok.2.2 rest rfl tail next
    exact q.advance ok.1 ok.2.1 ((op.lower bank 0).eval_preserves s.mem false) _ _

variable {m : Memory} {u v : ℤ} {k h i j w b : ℕ}

theorem init_small (x : Inputs m u v k h) (size : InputBits w u v k h) :
    SmallBlock w initOps m := by
  have one : bits (1 : ℤ) ≤ w := by change 1 ≤ w; have := input_width size; omega
  have zero : bits (0 : ℤ) ≤ w := Nat.zero_le _
  have count : addressBits k ≤ w := size.count
  simp [initOps, SmallBlock, Named.Op.lower, Op.writeAddress, Op.eval,
    Finsupp.update_apply, x.count, count, one, zero]

theorem step_small (s : Head u v k h i (j+1) m) (hu : 0 ≤ u) (hv : 0 < v)
    (size : InputBits w u v k h) (bound : SeriesBound b u v k) :
    SmallBlock (max w b) stepOps m := by
  have total := s.total
  have valid := partialSum_valid hu hv i
  have next := bound (i+1) (by omega)
  rw [partialSum] at next
  obtain ⟨ht, hn⟩ := step_products hu hv valid next
  have sub : (k : ℤ) - ((partialSum u v i).index + 1) = j := by rw [valid.index]; omega
  have count : addressBits j ≤ w := counter_bits (by omega : j ≤ k) size.count
  obtain ⟨n, den, f, idx⟩ := next
  simp only [ExpSum.step] at n den f idx
  simp [stepOps, SmallBlock, Named.Op.lower, Op.writeAddress, Op.eval, Finsupp.update_apply,
    s.inputs.numerator, s.inputs.denominator, s.inputs.count, s.fields.num, s.fields.den,
    s.fields.power, s.fields.index, s.one, sub]
  omega

theorem round_small {a : ExpSum} (dyadic : m 203 = scale h) (hs : bits (scale h) ≤ w)
    (f : Fields m a) (size : FieldBits b a) :
    SmallBlock (w + b + 1) roundOps m := by
  obtain ⟨prod, dividend, divisor⟩ := round_products hs size
  have quotient := (LinftySVP.Implementation.bits_ediv_le _ (a.num+a.num)).trans dividend
  simp [roundOps, SmallBlock, Named.Op.lower, Op.writeAddress, Op.eval, Finsupp.update_apply,
    dyadic, f.num, f.den, dividend, quotient]
  omega

theorem Budget.mono (q : Budget entry d s) {e : ℕ} (de : d ≤ e) : Budget entry e s := by
  refine ⟨fun a => (q.small a).imp_right (fun w => ⟨w.1, w.2.trans de⟩), q.peak.trans ?_⟩
  unfold peakBound
  omega

end CVPRelease.ExpLoop
