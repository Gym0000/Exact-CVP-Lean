import ExactCVP.ReleaseExpLoopRuns

/-!
# Placement and logarithmic charges

The same caller program executes both fragments. The intermediate state
at the end of the loop is also the state charged for the scale read.
-/

namespace CVPRelease.ExpLoop

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.Machine.Primitives
open Series

/-- A deterministic return in the caller's image, with the real clock,
the source prefix bounds and the write frame all on the same interval. -/
structure Return (W : Window) (L : ℕ) (P : Program) (s z : State)
    (t : Text) (steps : ℕ) (E : Finset ℕ) (post : Memory → Prop) : Prop where
  span : Span W L P s z steps
  pc : z.pc = s.pc + (lowered t).size
  live : z.halted = false
  value : post z.mem
  frame : SameOutside E s.mem z.mem
  written : WritePrefix P s steps E

variable {W : Window} {L n : ℕ} {P : Program} {s z : State} {t : Text}
  {E : Finset ℕ} {post : Memory → Prop}

theorem Exact.placed (p : Exact W t s.mem n E post) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered t) s.pc)) (limit : s.pc + (lowered t).size ≤ L) :
    ∃ z, Return W L P s z t n E post := by
  obtain ⟨m, path, res, frame, wr⟩ := p
  obtain ⟨z, mem, pc, running, actual⟩ := path s rfl
  exact ⟨z, actual P live code L limit, pc, running live, mem.symm ▸ res,
    mem.symm ▸ frame, wr P s rfl live code⟩

theorem Return.prefix_frame (r : Return W L P s z t n E post) (i : ℕ) (hi : i ≤ n)
    (q : State) (hq : q ∈ (run P i s).support) : SameOutside E s.mem q.mem :=
  r.written.frame i hi q hq

theorem Return.time (r : Return W L P s z t n E post) :
    z.time ≤ s.time + W.unit L * n := r.span.time

theorem same_state (h : PMF.pure s = PMF.pure z) : s = z := by
  apply (PMF.mem_support_pure_iff _ _).mp
  rw [← h]
  exact (PMF.mem_support_pure_iff _ _).mpr rfl

/-- Peel off the first real instruction for both the time and space proofs. -/
theorem block_tail {op : Named.Op (Fin 256)} {ops : Ops}
    (clean : coinFree (lowered (block (op :: ops))) = true) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered (block (op :: ops))) s.pc))
    (path : run P (op :: ops).length s = PMF.pure z) :
    let o := op.lower bank 0
    let q := s.advance (instructionCost s.mem o.instruction) (s.pc+1) (o.eval s.mem false) false
    coinFree (lowered (block ops)) = true ∧
      At P q.pc (fragment ctl (lowered (block ops)) q.pc) ∧
      run P ops.length q = PMF.pure z := by
  change (coinFree (.atom (op.lower bank 0)) && coinFree (lowered (block ops))) = true at clean
  obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp clean
  have det : ∀ a, op.lower bank 0 ≠ .fairBit a := by
    intro a eq
    rw [eq] at first
    cases first
  let c := Deterministic.atom ctl (op.lower bank 0) det
  have start : run P 1 s = PMF.pure (c.result s) := c.correct P s live code.first
  rw [List.length_cons, Nat.add_comm, run_add, start, PMF.pure_bind] at path
  exact ⟨rest, code.second, path⟩

/-- Sum of the machine's instruction costs, evaluated at successive memories. -/
noncomputable def blockCharge : Ops → Memory → ℕ
  | [], _ => 0
  | op :: ops, m => instructionCost m (op.lower bank 0).instruction +
      blockCharge ops ((op.lower bank 0).eval m false)

theorem block_charge {ops : Ops} (clean : coinFree (lowered (block ops)) = true)
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered (block ops)) s.pc))
    (path : run P ops.length s = PMF.pure z) :
    z.time = s.time + blockCharge ops s.mem := by
  induction ops generalizing s with
  | nil =>
    have same : s = z := same_state path
    rw [same, blockCharge, Nat.add_zero]
  | cons op ops ih =>
    obtain ⟨rest, tail, next⟩ := block_tail clean live code path
    rw [ih rest rfl tail next, blockCharge, ← Nat.add_assoc]
    rfl

/-- The scale multiplier pays for h+2 input bits, plus the unit in the
multiplication price. Both additions and the division pay their own costs. -/
def roundCharge (h : ℕ) (a : ExpSum) : ℕ :=
  (19 + (h+3) * (bits a.den + 1)) +
  (16 + bits (scale h * a.den) + bits a.num) +
  (16 + bits a.num + bits a.num) +
  (16 + (bits (scale h * a.den + a.num) + 1) * (bits (a.num + a.num) + 1))

theorem round_charge {h : ℕ} {a : ExpSum}
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered roundText) s.pc))
    (dyadic : s.mem 203 = scale h) (f : Fields s.mem a) (path : run P 4 s = PMF.pure z) :
    z.time = s.time + roundCharge h a := by
  rw [block_charge (ops := roundOps) roundText_clean live code path]
  have mulCost (m : Memory) : instructionCost m (.mul 20 203 22) =
      19 + (bits (m 203) + 1) * (bits (m 22) + 1) := rfl
  have addCost (m : Memory) : instructionCost m (.add 20 20 21) =
      16 + bits (m 20) + bits (m 21) := rfl
  have dblCost (m : Memory) : instructionCost m (.add 26 21 21) =
      16 + bits (m 21) + bits (m 21) := rfl
  have divCost (m : Memory) : instructionCost m (.ediv 20 20 26) =
      16 + (bits (m 20) + 1) * (bits (m 26) + 1) := rfl
  simp [roundOps, blockCharge, Named.Op.lower, Op.instruction, Op.eval, Finsupp.update_apply,
    mulCost, addCost, dblCost, divCost, dyadic, f.num, f.den, scale_bits, roundCharge,
    Nat.add_assoc]

variable {u v : ℤ} {k h w b : ℕ}

theorem sum_placed (room : 256 < W.hi) (wide : max w b ≤ (W.env 0).width)
    (x : Inputs s.mem u v k h) (hu : 0 ≤ u) (hv : 0 < v) (size : InputBits w u v k h)
    (bound : SeriesBound b u v k) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered sumText) s.pc)) (limit : s.pc + 18 ≤ L) :
    ∃ q, Return W L P s q sumText (sumTicks k) sumWrites (SumResult u v k h) :=
  (sum_exact room wide x hu hv size bound).placed live code limit

/-- One execution, split at the actual entry to the last four instructions.
The exit PC is the first address after the placed fragment. -/
theorem placed (room : 256 < W.hi) (wide : w + b + 1 ≤ (W.env 0).width)
    (x : Inputs s.mem u v k h) (hu : 0 ≤ u) (hv : 0 < v) (size : InputBits w u v k h)
    (bound : SeriesBound b u v k) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered text) s.pc)) (limit : s.pc + 22 ≤ L) :
    ∃ q z, Return W L P s q sumText (sumTicks k) sumWrites (SumResult u v k h) ∧
      Return W L P q z roundText 4 {20, 26} (Rounded h (partialSum u v k)) ∧
      Return W L P s z text (ticks k) writes (Result u v k h) ∧
      z.time = q.time + roundCharge h (partialSum u v k) := by
  obtain ⟨q, first⟩ := sum_placed room (by omega : max w b ≤ (W.env 0).width)
    x hu hv size bound live code.first (by omega : s.pc + 18 ≤ L)
  have atRound : At P q.pc (fragment ctl (lowered roundText) q.pc) := by
    rw [first.pc]
    exact code.second
  have fits : q.pc + (lowered roundText).size ≤ L := by
    rw [first.pc]
    exact limit
  have valid := partialSum_valid hu hv k
  obtain ⟨z, last⟩ := (round_exact room wide first.value.inputs.dyadic size.dyadic
    first.value.fields (bound k le_rfl) valid.positive valid.dominates).placed
    first.live atRound fits
  obtain ⟨y, full⟩ := (exact_run room wide x hu hv size bound).placed live code limit
  have both : run P (ticks k) s = PMF.pure z := (first.span.join last.span).run
  have eq : y = z := same_state (full.span.run.symm.trans both)
  subst y
  exact ⟨q, z, first, last, full, round_charge first.live atRound
    first.value.inputs.dyadic first.value.fields last.span.run⟩

/-- The upper bound uses the caller's address width. A lower bound exhibits
the charge for the multiply reading register 203 even when k is zero. -/
theorem charged_time (room : 256 < W.hi) (wide : w + b + 1 ≤ (W.env 0).width)
    (x : Inputs s.mem u v k h) (hu : 0 ≤ u) (hv : 0 < v) (size : InputBits w u v k h)
    (bound : SeriesBound b u v k) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered text) s.pc)) (limit : s.pc + 22 ≤ L) :
    ∃ z, Return W L P s z text (ticks k) writes (Result u v k h) ∧
      s.time + 19 + (h+3) * (bits (partialSum u v k).den + 1) ≤ z.time ∧
      z.time ≤ s.time + W.unit L * (13 * (k+1)) := by
  obtain ⟨q, z, first, _, full, charge⟩ := placed room wide x hu hv size bound live code limit
  have mq : q ∈ (run P (sumTicks k) s).support := by rw [first.span.run]; simp
  have before := FasterSVP.RAM.run_time_mono _ _ _ _ mq
  refine ⟨z, full, ?_, full.time.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (ticks_linear k)) _)⟩
  rw [charge]
  unfold roundCharge
  omega

end CVPRelease.ExpLoop
