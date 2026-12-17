import ExactCVP.ReleaseIntegerTableBuild

/-!
# A stored row at the physical Gaussian coin interface

The scale and all listed scores can have different width budgets. The
observed minimum costs no extra width, since it is one of the listed scores.
The physical cost here starts with the two input words already in place.
-/

namespace CVPRelease.IntegerTable

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open ScalarBounds (ratBits signedBits)
open Suffix (minimum lookup)

variable {N w t b : ℕ} {v : Fin N → ℚ} {Q : ℚ} {m : Memory} {P : Program} {s : State}

/-- Common magnitude budget for the two unreduced words, excluding sign. -/
def coinWidth (w t : ℕ) := 2*w+t+1

theorem minimum_width (hN : 0 < N) (hv : ∀ i, ratBits (v i) ≤ w) :
    ratBits (minimum v hN) ≤ w := by
  obtain ⟨i, hi⟩ := (Suffix.minimum_spec v hN).2
  rw [hi]
  exact hv i

/-- Per-row signed and magnitude widths. Precision is recorded in word 210. -/
theorem row_words (hN : 0 < N) (hQ : 0 < Q) (hv : ∀ i, ratBits (v i) ≤ w)
    (ht : ratBits Q ≤ t) (b : ℕ) (i : Fin N) :
    let x := exponentNum (v i) (minimum v hN) Q
    let y := exponentDen (v i) (minimum v hN) Q
    0 ≤ x ∧ 0 < y ∧ bits x ≤ coinWidth w t ∧ bits y ≤ coinWidth w t ∧
    signedBits x ≤ 2*w+t+2 ∧ signedBits y ≤ 2*w+t+1 ∧ signedBits (b : ℤ) ≤ b+1 := by
  have hm := minimum_width hN hv
  have cert := exponent_spec hQ (hv i) hm ht
  have h := signed_width hQ (hv i) hm ht
  refine ⟨exponentNum_nonneg ((Suffix.minimum_spec v hN).1 i) Q, cert.pos, cert.num,
    cert.den.trans (Nat.le_succ _), h.1, h.2, ?_⟩
  rw [ScalarBounds.signedBits_eq]
  exact Nat.succ_le_succ (GaussRAM.nat_bits b)

/-- Entry condition stated directly as signed products of the input fields. -/
def CoinInputs (m : Memory) (b : ℕ) (u lo Q : ℚ) : Prop :=
  m 210 = (b : ℤ) ∧
  m 211 = (u.num * (lo.den : ℤ) - lo.num * (u.den : ℤ)) * (Q.den : ℤ) ∧
  m 212 = (u.den : ℤ) * (lo.den : ℤ) * Q.num

theorem CoinInputs.gauss {u lo : ℚ} (h : CoinInputs m b u lo Q) :
    GaussRAM.Inputs m b (exponentNum u lo Q) (exponentDen u lo Q) :=
  ⟨h.1, h.2.1, h.2.2⟩

/-- The library composition judgment, with no scratch-word assumptions. -/
theorem coin_runs (hN : 0 < N) (hQ : 0 < Q) (hv : ∀ i, ratBits (v i) ≤ w)
    (ht : ratBits Q ≤ t) (hb : 0 < b) (i : Fin N)
    (input : CoinInputs m b (v i) (minimum v hN) Q) :
    Runs (GaussRAM.window (coinWidth w t + b)) GaussRAM.text m
      (201*b + 526) GaussRAM.writes
      (fun n => n 20 = (lookup (build v hN Q b) i : ℤ)) := by
  obtain ⟨hx, hy, bx, by', _⟩ := row_words hN hQ hv ht b i
  rw [lookup_coin v hN Q b hb]
  exact GaussRAM.coin_runs input.gauss hx hy bx by'

/-- Placed execution for any positive precision. The witness of the exact
instruction count also witnesses the charge, returned row and prefix frame.
The initial peak and space can include arbitrary caller data. -/
theorem execution (hN : 0 < N) (hQ : 0 < Q) (hv : ∀ i, ratBits (v i) ≤ w)
    (ht : ratBits Q ≤ t) (hb : 0 < b) (i : Fin N)
    (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered GaussRAM.text) s.pc))
    (input : CoinInputs s.mem b (v i) (minimum v hN) Q) :
    let x := exponentNum (v i) (minimum v hN) Q
    let y := exponentDen (v i) (minimum v hN) Q
    let B := coinWidth w t + b
    ∃ (z : State) (n : ℕ), n = GaussRAM.steps b x y ∧ n ≤ 201*b + 526 ∧
      run P n s = PMF.pure z ∧ z.pc = s.pc + 111 ∧ z.halted = false ∧
      z.mem 20 = (lookup (build v hN Q b) i : ℤ) ∧ GaussRAM.Result b x y z.mem ∧
      SameOutside GaussRAM.writes s.mem z.mem ∧
      PrefixIn GaussRAM.text s.mem n GaussRAM.writes ∧ WritePrefix P s n GaussRAM.writes ∧
      (∀ j ≤ n, ∀ u ∈ (run P j s).support,
        SameOutside GaussRAM.writes s.mem u.mem ∧ GaussRAM.Inputs u.mem b x y) ∧
      LinkedBounds.PrefixBounds P s n 258 (GaussRAM.width B) ∧
      (∃ q op, GaussRAM.PriceTrace P s z n q op ∧
        z.time = s.time + ∑ j ∈ Finset.range n, instructionCost (q j).mem (op j)) ∧
      z.peak ≤ max s.peak (space s.mem + 19*(2*GaussRAM.width B+11)) ∧
      z.time ≤ s.time + GaussRAM.unitCost B (addressBits (max 258 (s.pc+111))) * n ∧
      z.time ≤ s.time + GaussRAM.unitCost B (addressBits (max 258 (s.pc+111))) *
        (201*b + 526) := by
  obtain ⟨hx, hy, bx, by', _⟩ := row_words hN hQ hv ht b i
  obtain ⟨z, n, count, bound, path, pc, running, out, rest⟩ :=
    GaussRAM.execution live code input.gauss hx hy bx by'
  refine ⟨z, n, count, bound, path, pc, running, ?_, out, rest⟩
  rw [lookup_coin v hN Q b hb]
  exact out.answer

#print axioms GaussRAM.text
#print axioms coinWidth
#print axioms minimum_width
#print axioms CoinInputs
#print axioms CoinInputs.gauss
#print axioms row_words
#print axioms coin_runs
#print axioms execution

end CVPRelease.IntegerTable
