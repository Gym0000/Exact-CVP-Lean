import ExactCVP.ReleaseDebitSeed

/-! # Agreement of the physical online flag with the batch meter -/

namespace CVPRelease.Debit

open CVP.BlockSearch BudgetGate
open CVP.Parameters (Schedule)
open TileCount (Rows volume side countBits)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

/-- Start immediately after the two seed instructions. If the pair gate
declines, no group is requested, including when all group prices are zero. -/
structure Online (P : Program) (d : Request) (link : Link) (s : State) (xs : Rows)
    (es : List Event) (paid rest : Rows) (z : State) : Prop where
  init : Initialized d s.mem
  declined : d.pass = false → es = [] ∧ paid = [] ∧ rest = xs ∧ z = s
  active : d.pass = true → Trace P d.c d.n d.v link s (d.cap-d.total) xs es paid rest z

variable {P : Program} {d : Request} {s z : State} {link : Link}
    {xs paid rest : Rows} {es : List Event}

theorem online (init : Initialized d s.mem)
    (host : d.pass = true → Supplies P d.c d.n d.v link s (d.cap-d.total) xs) :
    ∃ es paid rest z, Online P d link s xs es paid rest z := by
  cases pass : d.pass with
  | false => exact ⟨[], [], xs, s, init, fun _ => ⟨rfl, rfl, rfl, rfl⟩, by simp [pass]⟩
  | true =>
    obtain ⟨events, paid, rest, z, h⟩ := execute init.credit (host pass)
    exact ⟨events, paid, rest, z, init, by simp [pass], fun _ => h⟩

theorem Online.success_iff (h : Online P d link s xs es paid rest z) :
    (d.pass = true ∧ rest = []) ↔ d.answer (TileCount.total d.n d.v xs) = true := by
  cases pass : d.pass with
  | false => simp [Request.answer_of_fail pass]
  | true =>
    rw [(h.active pass).success_iff, bill_total, Request.answer_of_pass pass,
      decide_eq_true_eq, d.quota_iff, Request.price]
    simp

theorem Online.flag (h : Online P d link s xs es paid rest z) :
    z.mem 136 = ((d.answer (TileCount.total d.n d.v xs)).toNat : ℤ) := by
  cases pass : d.pass with
  | false =>
    rw [(h.declined pass).2.2.2, h.init.flag, pass, Request.answer_of_fail pass]
  | true =>
    have last := (h.active pass).final_flag (fun _ => by simp [h.init.flag, pass])
    rw [last]
    have eq := h.success_iff
    by_cases done : rest = []
    · simp [done, eq.mp ⟨pass, done⟩]
    · have off := Bool.eq_false_iff.mpr (fun ok => done (eq.mpr ok).2)
      simp [done, off]

theorem Online.meter (h : Online P d link s xs es paid rest z) :
    (z.mem 136 = 1 ↔ Meter.accept d.c d.n d.u d.v d.pairs
      (TileCount.scheduleCount d.n d.v xs) = true) ∧
    (z.mem 136 = 1 ↔ d.total + bill d.c d.n d.v xs ≤ d.cap) ∧
    (z.mem 136 = 1 ↔ d.pass = true ∧ rest = []) := by
  have bit : z.mem 136 = 1 ↔ d.answer (TileCount.total d.n d.v xs) = true := by
    rw [h.flag]
    cases d.answer (TileCount.total d.n d.v xs) <;> decide
  refine ⟨by rw [← TileCount.total_schedules]; exact bit, ?_, bit.trans h.success_iff.symm⟩
  rw [bit, bill_total]
  exact Meter.accept_iff ..

/-- Direct comparison to the word of any successful execution proof of
the existing two gates with the mathematical aggregate count. -/
theorem Online.same_as_gate {u : Memory} (h : Online P d link s xs es paid rest z)
    (batch : d.Result (TileCount.total d.n d.v xs) u) : z.mem 136 = u 211 :=
  h.flag.trans batch.accepted.symm

theorem Online.balance (h : Online P d link s xs es paid rest z) :
    s.mem 135 - z.mem 135 = (es.map Event.debit).sum ∧
    (es.map Event.debit).sum = ((d.price * TileCount.scheduleCount d.n d.v paid : ℕ) : ℤ) ∧
    z.mem 135 = ((d.cap - d.total - bill d.c d.n d.v paid : ℕ) : ℤ) := by
  cases pass : d.pass with
  | false =>
    obtain ⟨rfl, rfl, _, rfl⟩ := h.declined pass
    simp [TileCount.scheduleCount, bill, h.init.credit]
  | true =>
    have paidFor := (h.active pass).account
    exact ⟨paidFor.1, paidFor.2.1, paidFor.2.2.1⟩

/-- Interleave the physically placed seed and calls. Each caller transition
is accounted for separately in the first summand of the remaining ticks. -/
theorem from_gate (ready : d.Ready s.mem) (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered seed) s.pc))
    (host : ∀ a : State, run P 2 s = PMF.pure a → Initialized d a.mem →
      d.pass = true → Supplies P d.c d.n d.v link a (d.cap-d.total) xs)
    (physical : ∀ row x y, link row x y → ∃ k, run P k x = PMF.pure y) :
    ∃ a es paid rest z k, run P 2 s = PMF.pure a ∧ SameOutside seedCells s.mem a.mem ∧
      WritePrefix P s 2 seedCells ∧ Online P d link a xs es paid rest z ∧
      run P (2 + (k + (es.map Event.ticks).sum)) s = PMF.pure z ∧
      z.mem 136 = ((d.answer (TileCount.total d.n d.v xs)).toNat : ℤ) ∧
      (z.mem 136 = 1 ↔ d.total + bill d.c d.n d.v xs ≤ d.cap) := by
  obtain ⟨a, _, _, step, _, init, fr, pre, _, _⟩ := seed_placed ready live placed
  obtain ⟨es, paid, rest, z, h⟩ := online init (host a step init)
  have path : ∃ k, run P (k + (es.map Event.ticks).sum) a = PMF.pure z := by
    cases pass : d.pass with
    | false =>
      obtain ⟨rfl, _, _, rfl⟩ := h.declined pass
      exact ⟨0, rfl⟩
    | true => exact (h.active pass).compose physical
  obtain ⟨k, done⟩ := path
  refine ⟨a, es, paid, rest, z, k, step, fr, pre, h, ?_, h.flag, h.meter.2.1⟩
  rw [run_add, step, PMF.pure_bind, done]

#print axioms online
#print axioms Online.success_iff
#print axioms Online.meter
#print axioms Online.same_as_gate
#print axioms Online.balance
#print axioms from_gate

end CVPRelease.Debit
