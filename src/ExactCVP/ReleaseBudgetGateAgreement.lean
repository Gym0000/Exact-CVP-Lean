import ExactCVP.ReleaseBudgetGateHost

/-!
# Exact decisions and all natural input widths

The gate reports ordinary zero/one words. Even on failure the full signed
balance is available. In particular equality of the fixed cost and the
limit is distinguished from a strictly negative balance.
-/

namespace CVPRelease.BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)

def pairBit (m : Memory) : Bool := decide (m 210 = 1)
def finalBit (m : Memory) : Bool := decide (m 211 = 1)

variable {d : Request} {m u : Memory} {p t B : ℕ} {w : Window}

theorem Request.Ready.agreement (out : d.Ready u) :
    pairBit u = Meter.admitPairs d.c d.n d.u d.v d.pairs := by
  change pairBit u = d.pass
  rw [pairBit, out.bit]
  cases d.pass <;> decide

theorem Request.Result.agreement (out : d.Result t u) :
    pairBit u = Meter.admitPairs d.c d.n d.u d.v d.pairs ∧
    finalBit u = Meter.accept d.c d.n d.u d.v d.pairs t := by
  refine ⟨out.toReady.agreement, ?_⟩
  change finalBit u = d.answer t
  rw [finalBit, out.accepted]
  cases d.answer t <;> decide

theorem Request.Result.exact (out : d.Result t u) :
    (u 210 = 1 ↔ d.total ≤ d.cap) ∧
    (u 211 = 1 ↔ d.total + d.price*t ≤ d.cap) ∧
    (u 211 = 1 ↔ u 210 = 1 ∧ t ≤ d.quota) := by
  have one : u 210 = 1 ↔ d.total ≤ d.cap := by
    rw [← d.pass_iff]
    have e : pairBit u = d.pass := out.agreement.1
    rw [← e, pairBit, decide_eq_true_eq]
  have two : u 211 = 1 ↔ d.total + d.price*t ≤ d.cap := by
    rw [← show decide (u 211 = 1) = true ↔ u 211 = 1 by simp]
    rw [show decide (u 211 = 1) = _ from out.agreement.2]
    exact Meter.accept_iff ..
  refine ⟨one, two, ?_⟩
  rw [two, one, d.quota_iff]
  omega

theorem Request.Result.no_tiles (out : d.Result 0 u) : u 211 = u 210 := by
  have eq : d.answer 0 = d.pass := by
    cases h : d.pass with
    | false => exact answer_of_fail h _
    | true => simp [answer_of_pass h]
  rw [out.accepted, out.bit, eq]

/-- At the first boundary the second test accepts exactly the zero count. -/
theorem Request.Result.full (out : d.Result t u) (edge : d.total = d.cap) :
    u 210 = 1 ∧ u 212 = 0 ∧ (u 211 = 1 ↔ t = 0) := by
  have z : d.quota = 0 := by simp [Request.quota, edge]
  have ok := out.exact.1.mpr edge.le
  exact ⟨ok, by rw [out.balance, edge, sub_self], by rw [out.exact.2.2, z]; simp [ok]⟩

/-- Exact equality of the full integer price with the limit is accepted. -/
theorem Request.Result.at_limit (out : d.Result t u) (edge : d.total + d.price*t = d.cap) :
    u 210 = 1 ∧ u 211 = 1 :=
  ⟨out.exact.1.mpr (by omega), out.exact.2.1.mpr edge.le⟩

/-- The largest admissible tile count is accepted even with a nonzero remainder. -/
theorem Request.Result.at_quota (out : d.Result d.quota u) (ok : d.total ≤ d.cap) :
    u 210 = 1 ∧ u 211 = 1 := by
  have bit := out.exact.1.mpr ok
  exact ⟨bit, out.exact.2.2.mpr ⟨bit, le_rfl⟩⟩

theorem Request.Result.too_many (out : d.Result t u) (large : d.quota < t) :
    u 211 = 0 := by
  have no : u 211 ≠ 1 := fun h => large.not_ge (out.exact.2.2.mp h).2
  rw [out.accepted] at no ⊢
  cases h : d.answer t <;> simp [h] at no ⊢

theorem Request.Result.too_costly (out : d.Result t u) (large : d.cap < d.total) :
    u 210 = 0 ∧ u 211 = 0 ∧ u 212 < 0 := by
  have fail : d.pass = false := Bool.eq_false_iff.mpr (fun h => large.not_ge (d.pass_iff.mp h))
  rw [out.bit, out.accepted, out.balance, answer_of_fail fail, fail]
  simp [large]

/-- Simultaneous logical and physical postconditions. The pointer and count
are preserved even when their initial values are outside the advertised widths. -/
structure Output (d : Request) (t : ℕ) (m y : Memory) : Prop extends d.Result t y where
  decisions : pairBit y = Meter.admitPairs d.c d.n d.u d.v d.pairs ∧
    finalBit y = Meter.accept d.c d.n d.u d.v d.pairs t
  descriptors : ∀ a, 200 ≤ a → a ≤ 206 → y a = m a
  beyond : ∀ a, 256 < a → y a = m a

theorem output_of_frame (out : d.Result t u) (fr : SameOutside writes m u) :
    Output d t m u := by
  refine ⟨out, out.agreement, ?_, ?_⟩
  · intro a lo hi
    apply fr
    simp [writes, firstWrites, secondWrites, scratch]
    omega
  · intro a high
    apply fr
    simp [writes, firstWrites, secondWrites, scratch]
    omega

theorem gate_agreement (r : Room w d.n B) (fit : d.Fits B) (i : d.AtInput m)
    (count : d.pass = true → Measured w B m p t) :
    Runs w gate m (ticks d.n) writes (Output d t m) :=
  (gate_run r fit i count).result (fun _ fr out => output_of_frame out fr)

namespace Request

/-- The width of the actual unsigned inputs. A rejected request pays for
none of the bits of a potential tile count. -/
def dataWidth (d : Request) (t : ℕ) : ℕ :=
  max (max (Nat.size d.c.h) (Nat.size d.c.q))
    (max (max (Nat.size d.u) (Nat.size d.v))
      (max (Nat.size d.pairs) (if d.pass then Nat.size t else 0)))

theorem fits_dataWidth (d : Request) (t : ℕ) (hh : 2 ≤ d.c.h) (hq : 100000 ≤ d.c.q) :
    d.Fits (d.dataWidth t) := by
  refine ⟨hh, hq, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Nat.size_le.mp <;> unfold dataWidth <;> omega

theorem measured_dataWidth (valid : 256 < p) (count : d.pass = true → CountAt m p t)
    (pass : d.pass = true) :
    Measured (localWindow d.n (d.dataWidth t) (endpoint d.pass p)) (d.dataWidth t) m p t := by
  refine ⟨count pass, valid, by simp [localWindow, endpoint, pass], Nat.size_le.mp ?_⟩
  rw [dataWidth, ite_eq_left pass]
  omega

end Request

/-- Arbitrarily large natural counts are allowed. The concrete width and
address bound scale with their actual encodings, with no truncation. -/
theorem gate_any_size (hh : 2 ≤ d.c.h) (hq : 100000 ≤ d.c.q) (i : d.AtInput m)
    (count : d.pass = true → 256 < p ∧ CountAt m p t) :
    Runs (localWindow d.n (d.dataWidth t) (endpoint d.pass p)) gate m
      (ticks d.n) writes (Output d t m) := by
  have high : 256 < endpoint d.pass p := by
    cases h : d.pass with
    | false => exact Nat.lt_succ_self 256
    | true => exact Nat.lt_succ_of_lt (count h).1
  apply gate_agreement ⟨high, le_rfl⟩ (d.fits_dataWidth t hh hq) i (p := p)
  exact fun h => Request.measured_dataWidth (count h).1 (fun ok => (count ok).2) h

#print axioms gate_agreement
#print axioms gate_any_size

end CVPRelease.BudgetGate
