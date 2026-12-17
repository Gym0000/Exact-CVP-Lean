import ExactCVP.ReleaseScalarLoopSpace

/-! # Placed execution, charged time and arbitrary continuation -/

namespace CVPRelease.ScalarLoop

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI
open ScalarBounds (ratBits attempts)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

/-- The caller pays for relocated jump targets as well as data addresses. -/
def charge (W : Window) (L w p : ℕ) :=
  let A := ScalarBounds.bits (max W.hi L)
  (1 + 3*A + Nat.pow (W.width + A + 3) 2) * polynomial w p

theorem charge_unit (W : Window) (L w p : ℕ) :
    charge W L w p = W.unit L * polynomial w p := by
  unfold charge
  rw [ScalarBounds.bits_eq_size]
  rfl

theorem charge_eq (W : Window) (L w p : ℕ) :
    charge W L w p =
      let A := addressBits (max W.hi L)
      (1 + 3*A + (W.width + A + 3)^2) * polynomial w p := charge_unit W L w p

/-- All fields concern the same physical execution in the same caller. -/
structure Execution (W : Window) (L : ℕ) (P : Program) (s z : State)
    {q c : ℚ} {p : ℕ} (hq : 0 < q) (w src : ℕ) (x : Scalar.Tape (tapeSize q c p))
    (n : ℕ) : Prop where
  result : Result hq src x z.mem
  account : Accounting W s.mem z.mem x w n
  pc : z.pc = s.pc + 272
  live : z.halted = false
  span : Span W L P s z n
  frame : SameOutside writes s.mem z.mem
  pre : PrefixIn text s.mem n writes
  stores : WritePrefix P s n writes
  data : LocalPrefix P s.pc s n W.hi (W.env 272).width
  cost : ∃ states ops, GaussRAM.PriceTrace P s z n states ops ∧
    z.time = s.time + ∑ j ∈ Finset.range n, instructionCost (states j).mem (ops j)
  peak : z.peak ≤ max s.peak (space s.mem + 38*(2*(W.env 272).width+11))
  time : z.time ≤ s.time + charge W L w p

variable {W : Window} {L w p src n : ℕ} {P : Program} {s z : State}
  {q c : ℚ} {hq : 0 < q} {x : Scalar.Tape (tapeSize q c p)}

theorem Execution.continue_run (e : Execution W L P s z hq w src x n) (extra : ℕ) :
    run P (n + extra) s = run P extra z := by
  rw [run_add, e.span.run, PMF.pure_bind]

theorem Execution.actual_charge (e : Execution W L P s z hq w src x n) :
    z.time ≤ s.time + W.unit L * ticksFor q c w p (used z.mem) :=
  e.span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ e.account.actual) _)

/-- Even before setup has finished, all five inputs, every tag, and
the host's high bank survive. The range includes all tags past the tape. -/
theorem Execution.preserved (e : Execution W L P s z hq w src x n)
    (high : 257 < src) {j : ℕ} (hj : j ≤ n) {v : State} (hv : v ∈ (run P j s).support) :
    SameOutside writes s.mem v.mem ∧ Input v.mem q c p ∧
      Pilot.B.Tagged v.mem src (List.ofFn x) ∧
      ∀ i, 248 ≤ i → i ≠ 256 → v.mem i = s.mem i := by
  have fr := e.stores.frame j hj v hv
  have back : SameOutside writes z.mem v.mem := fun i hi =>
    (fr i hi).trans (e.frame i hi).symm
  exact ⟨fr, input_frame back e.result.header.toInput, tags_frame high back e.result.tags,
    fun i low ne => protected_cells fr i (by omega)⟩

/-- Return values and actual fuel can be fixed before choosing the host
program or its jump limit. Entry time and peak are unconstrained. -/
theorem placed (b : Bounds W q c w p src) (input : Input s.mem q c p)
    (base : s.mem 225 = (src : ℤ)) (tags : Pilot.B.Tagged s.mem src (List.ofFn x))
    (live : s.halted = false) :
    ∃ z n, ∀ P, At P s.pc (fragment ctl (lowered text) s.pc) → ∀ L, s.pc + 272 ≤ L →
      Execution W L P s z b.positive w src x n := by
  obtain ⟨m, k, path, account, result, fr, pre⟩ := certificate b input base tags
  obtain ⟨z, mem, pc, running, actual⟩ := path s rfl
  rw [text_size] at pc
  subst m
  refine ⟨z, k, fun P code L limit => ?_⟩
  have span := actual P live code L (by rw [text_size]; exact limit)
  have wr := pre P s rfl live code
  have data := local_prefix path live code
  obtain ⟨states, ops, tr⟩ := data.trace span.run
  refine ⟨result, account, pc, running live, span, fr, pre, wr, data, ⟨states, ops, tr, tr.time⟩,
    peak_bound tr data pc wr, ?_⟩
  rw [charge_unit]
  exact span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ account.poly) _)

/-- For an actual placement the whole caller length suffices as the price limit. -/
theorem execution_of_width (hq : 0 < q) (hp : 1 ≤ p) (hw : ratBits q ≤ w) (hc : ratBits c ≤ w)
    (input : Input s.mem q c p) (base : s.mem 225 = (src : ℤ)) (high : 257 < src)
    (tags : Pilot.B.Tagged s.mem src (List.ofFn x))
    (room : src + tapeSize q c p ≤ W.hi) (wide : width (w+p) ≤ W.width)
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered text) s.pc)) :
    ∃ z n, Execution W P.length P s z hq w src x n := by
  obtain ⟨z, k, exec⟩ := placed (W := W) (w := w)
    ⟨hq, hp, hw, hc, high, room, wide⟩ input base tags live
  exact ⟨z, k, exec P code P.length (placement_limit code)⟩

theorem execution (hq : 0 < q) (hp : 1 ≤ p) (hw : ratBits q ≤ w) (hc : ratBits c ≤ w)
    (input : Input s.mem q c p) (base : s.mem 225 = (src : ℤ)) (high : 257 < src)
    (tags : Pilot.B.Tagged s.mem src (List.ofFn x))
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered text) s.pc)) :
    ∃ z n, Execution (window src (tapeSize q c p) (w+p) high) P.length P s z hq w src x n :=
  execution_of_width hq hp hw hc input base high tags le_rfl le_rfl live code

end CVPRelease.ScalarLoop
