import ExactCVP.ReleaseTileCountGate

/-!
# Placement, memory bounds and bit cost on the same execution

The local address bound is exclusive. The word budget is the rank plus
the data allowance and ten bits for the gates. The physical envelope also
accounts for addresses and the placement PC. Seven extra bits cover either
fixed fragment, including the PC immediately after its last instruction.
-/

namespace CVPRelease.TileCount

open CVP.BlockSearch BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

def top (p base g : ℕ) := max (p+1) (base+2*g)

def accessEnd (pass : Bool) (p base g : ℕ) := if pass then top p base g else 257

def allowance (pass : Bool) (b : ℕ) := if pass then countBits b else b

/-- A is the width of the local exclusive bound, P is the entry PC width. -/
def wordWidth (n B A P : ℕ) := n+B+10+(A+P+7)+2

def bitCost (n B A P k : ℕ) := (1 + 3*(A+P+7) + (wordWidth n B A P + 1)^2) * k

variable {w : Window} {m : Memory} {d : Request} {b base p n B hi k : ℕ}
    {xs : Rows} {code : Text} {E : Finset ℕ} {post : Memory → Prop}

theorem top_width (hg : xs.length < 2^b) (p base : ℕ) :
    addressBits (top p base xs.length) ≤ addressBits p + addressBits base + b + 2 := by
  have hp : p < 2^addressBits p := Nat.size_le.mp le_rfl
  have ha : base < 2^addressBits base := Nat.size_le.mp le_rfl
  let a := addressBits p + addressBits base + b
  have hp' : p < 2^a := hp.trans_le (Nat.pow_le_pow_right (by decide) (by unfold a; omega))
  have ha' : base < 2^a := ha.trans_le (Nat.pow_le_pow_right (by decide) (by unfold a; omega))
  have hg' : xs.length < 2^a := hg.trans_le (Nat.pow_le_pow_right (by decide) (by unfold a; omega))
  apply Nat.size_le.mpr
  change max (p+1) (base+2*xs.length) < 2^(a+2)
  rw [pow_add]
  omega

private theorem pc_width (x s : ℕ) (len : s ≤ 89) :
    addressBits (x+s) ≤ addressBits x + 7 := by
  have h : x < 2^addressBits x := Nat.size_le.mp le_rfl
  apply Nat.size_le.mpr
  rw [pow_add]
  omega

private theorem cost_le {pc z : ℕ} (ret : z = pc+(lowered code).size)
    (size : (lowered code).size ≤ 89) :
    (localWindow n B hi).unit z * k ≤ bitCost n B (addressBits hi) (addressBits pc) k ∧
    ((localWindow n B hi).env z).width ≤ wordWidth n B (addressBits hi) (addressBits pc) := by
  have pcle : addressBits z ≤ addressBits pc + 7 := ret ▸ pc_width pc _ size
  have addr : addressBits (max hi z) ≤ addressBits hi + addressBits pc + 7 := by
    rcases le_total hi z with h | h
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left h]
      omega
  simp only [Window.unit, Window.env, price, localWindow, bitCost, wordWidth]
  exact ⟨Nat.mul_le_mul_right _ (Nat.add_le_add (by omega)
    (Nat.pow_le_pow_left (by omega) 2)), by omega⟩

/-- One result memory and one actual instruction count work at every
placement. Both spans belong to that execution. The smaller span supplies
operand and address bounds independent of unused space in the caller. -/
def Certificate (w : Window) (code : Text) (m : Memory) (n B hi k : ℕ)
    (E : Finset ℕ) (post : Memory → Prop) : Prop :=
  ∃ (u : Memory) (j : ℕ), Steps w code m u j ∧ j ≤ k ∧ post u ∧
    SameOutside E m u ∧ PrefixIn code m j E ∧
    ∀ (P : Program) (s : State), s.mem = m → s.halted = false →
      At P s.pc (fragment ctl (lowered code) s.pc) →
      ∃ z : State, z.mem = u ∧ z.pc = s.pc + (lowered code).size ∧ z.halted = false ∧
        run P j s = PMF.pure z ∧ Span w z.pc P s z j ∧
        Span (localWindow n B hi) z.pc P s z j ∧ WritePrefix P s j E ∧ AccessBelow P s j hi ∧
        ((localWindow n B hi).env z.pc).width ≤ wordWidth n B (addressBits hi) (addressBits s.pc) ∧
        z.time ≤ s.time + bitCost n B (addressBits hi) (addressBits s.pc) k

theorem Certificate.runs (h : Certificate w code m n B hi k E post) :
    Runs w code m k E post := by
  obtain ⟨u, j, steps, le, done, fr, pre, _⟩ := h
  exact ⟨u, j, steps, le, done, fr, pre⟩

theorem certify (r : Room w n B) (cells : hi ≤ w.hi) (size : (lowered code).size ≤ 89)
    (h : Runs (localWindow n B hi) code m k E post) :
    Certificate w code m n B hi k E post := by
  obtain ⟨u, j, steps, le, done, fr, pre⟩ := h
  refine ⟨u, j, widenSteps cells r.width steps, le, done, fr, pre, ?_⟩
  intro P s hm live placed
  obtain ⟨z, mem, pc, running, path⟩ := steps s hm
  have paid := path P live placed z.pc pc.ge
  obtain ⟨priceLe, widthLe⟩ := cost_le (n := n) (B := B) (hi := hi) (k := k) pc size
  exact ⟨z, mem, pc, running live, paid.run, widenSpan cells r.width paid, paid,
    pre P s hm live placed, span_access paid, widthLe,
    paid.time.trans (Nat.add_le_add_left ((Nat.mul_le_mul_left _ le).trans priceLe) _)⟩

theorem Stream.end_le (s : Stream w b m p base xs) : top p base xs.length ≤ w.hi :=
  max_le s.low s.stop

theorem Stream.localize (s : Stream w b m p base xs) (n : ℕ) :
    Stream (localWindow n (countBits b) (top p base xs.length)) b m p base xs :=
  ⟨⟨s.toFields, le_max_right .., s.free⟩, s.high, Nat.lt_of_succ_le (le_max_left ..),
    s.dest, s.start, s.groups, s.data⟩

private theorem localRoom (s : Stream w b m p base xs) (n : ℕ) :
    Room (localWindow n (countBits b) (top p base xs.length)) n (countBits b) :=
  ⟨s.high.trans_le ((Nat.le_succ p).trans (le_max_left ..)), le_rfl⟩

/-- The complete counter, with physical write-prefix protection of all
thirteen interface cells and the exact sum of schedule lengths at p. -/
theorem counter_correct (r : Room w d.n (countBits b)) (hv : d.v < 2^b)
    (i : d.Ready m) (s : Stream w b m p base xs) :
    Certificate w counter m d.n (countBits b) (top p base xs.length) (fuel d.n xs.length)
      (footprint p) (fun u => d.Ready u ∧
        Measured w (countBits b) u p (scheduleCount d.n d.v xs) ∧
        ∀ a, 200 ≤ a → a ≤ 212 → u a = m a) := by
  apply certify r s.end_le (by rw [counter_size]; decide)
  apply (counter_schedules (localRoom s d.n) hv i (s.localize d.n)).result
  rintro u _ ⟨ready, h, keep⟩
  exact ⟨ready, ⟨h.toCountAt, s.high, s.low, h.width⟩, keep⟩

/-- No pointer, stream, length, group bound or increased width. The local
span excludes every access above 256, including effective addresses. -/
theorem reject_correct (r : Room w d.n b) (fit : d.Fits b) (i : d.AtInput m)
    (fail : d.pass = false) :
    Certificate w program m d.n b 257 (firstTicks d.n + 4) writes
      (fun u => u 210 = 0 ∧ u 211 = 0 ∧ ∀ t, d.Result t u) :=
  certify r r.bank program_size.le (reject_run ⟨by change 256 < 257; decide, le_rfl⟩ fit i fail)

/-- Complete gate and scan at arbitrary placement. Stream hypotheses,
address range, write set, fuel and the extra data bits all short circuit. -/
theorem program_correct (r : Room w d.n (allowance d.pass b)) (fit : d.Fits b)
    (i : d.AtInput m) (stream : d.pass = true → Stream w b m p base xs) :
    Certificate w program m d.n (allowance d.pass b) (accessEnd d.pass p base xs.length)
      (programFuel d.pass d.n xs.length) (domain d.pass p)
      (Report d p (total d.n d.v xs) m) := by
  cases h : d.pass with
  | false =>
    rw [h] at r
    apply certify r r.bank program_size.le
    apply (reject_run (w := localWindow d.n b 257) ⟨by change 256 < 257; decide, le_rfl⟩ fit i h).result
    rintro u fr ⟨_, _, out⟩
    exact report_of_frame (out _) (by simp [h]) (by simp [h]) (by rw [h]; exact fr)
  | true =>
    rw [h] at r
    have s := stream h
    apply certify r s.end_le program_size.le
    have runs := program_run (localRoom s d.n) fit i (fun _ => s.localize d.n)
    rw [h] at runs
    exact runs

#print axioms top_width
#print axioms certify
#print axioms counter_correct
#print axioms reject_correct
#print axioms program_correct

end CVPRelease.TileCount
