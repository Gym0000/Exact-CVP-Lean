import ExactCVP.ReleaseWalkInitLaw

/-! # Polynomial envelopes at fixed addresses and necessary address charges -/

namespace CVPRelease.WalkInit

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open TapeRAM (Call Ticket numberLaw numberLaw_mem)

open LinftySVP.Algorithm.LinkedBounds

variable {N h p F tape base dst : ℕ} {s z : State} {H : Program} {x : Block N}
  {ret : Ticket (Walk.multiplierBits N (height x)) → State}

/-- At a fixed placement and header address the coefficient is constant
over all input blocks, bank sizes, and lengths of the continuation. -/
def coefficient (p pc : ℕ) := 40000 * ((max p (pc+82)).log2+1)^3

theorem time_le_fixed (N h p F pc : ℕ) :
    time N h p F pc ≤ coefficient p pc * sizeParam h (padSize N h) F ^ 3 := by
  let a := max p (pc+82)
  have side : (max F a).log2 ≤ F.log2 + a.log2 := by
    rcases le_total F a with e | e
    · rw [max_eq_right e]; omega
    · rw [max_eq_left e]; omega
  have fac : sizeParam h (padSize N h) (max F a) ≤
      (a.log2+1) * sizeParam h (padSize N h) F := by
    have pos : 1 ≤ sizeParam h (padSize N h) F := Nat.succ_pos _
    have inc := Nat.mul_le_mul_left a.log2 pos
    rw [Nat.add_mul, one_mul]
    unfold sizeParam at *
    omega
  refine (time_le_any N h p F pc).trans
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fac 3)).trans_eq ?_)
  rw [mul_pow, ← Nat.mul_assoc]
  rfl

theorem Resources.price (res : Resources H s N h tape p F) {K : ℕ}
    (bound : time N h p F s.pc ≤ K * sizeParam h (padSize N h) F ^ 3) :
    let n := sizeParam h (padSize N h) F
    (charge N h p F s.pc).fits ⟨200*n, K*n^3⟩ ∧
    TapeRAM.PrefixSafe H s (ticks N h) (K*n^3) (writes tape N h) := by
  refine ⟨⟨ticks_le N h F, bound⟩, ?_⟩
  intro j hj u hu
  obtain ⟨live, fr, time, peak, sparse⟩ := res.safe j hj u hu
  exact ⟨live, fr, time.trans (Nat.add_le_add_left bound _),
    peak.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _),
    sparse.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _)⟩

/-- All placements and wire pointers, with no address side conditions. -/
theorem Resources.fixed (res : Resources H s N h tape p F) :
    let n := sizeParam h (padSize N h) F
    let K := coefficient p s.pc
    (charge N h p F s.pc).fits ⟨200*n, K*n^3⟩ ∧
    TapeRAM.PrefixSafe H s (ticks N h) (K*n^3) (writes tape N h) :=
  res.price (time_le_fixed N h p F s.pc)

/-- A uniform cubic for all wire locations in the bank's address range.
Only the absolute placement enters the coefficient. -/
theorem Resources.placed (res : Resources H s N h tape p F) (hp : p ≤ F) :
    let n := sizeParam h (padSize N h) F
    let K := 40000 * ((s.pc+82).log2+1)^3
    (charge N h p F s.pc).fits ⟨200*n, K*n^3⟩ ∧
    TapeRAM.PrefixSafe H s (ticks N h) (K*n^3) (writes tape N h) :=
  res.price (time_le_placed N h s.pc hp)

private theorem copy_price (a : Args s.mem N h tape p) :
    s.time + p.size ≤ (Pilot.B.drawExec loadOps s).time := by
  simp only [loadOps, Pilot.B.drawExec, Named.Op.lower, bank_address_zero, Op.instruction,
    Op.eval, FasterSVP.RAM.State.advance, instructionCost, FasterSVP.RAM.Instr.cost,
    Finsupp.update_apply, Nat.reduceEqDiff, ↓reduceIte, a.header]
  change s.time + FasterSVP.RAM.bits (p : ℤ) ≤ _
  omega

/-- A lower bound on the real elapsed clock, independent of the upper
estimate. The fifth instruction reads the header pointer and the seventh
is a test with absolute destination pc + 9. Both widths are charged. -/
theorem address_charge (a : Input s.mem x base dst tape p F) (live : s.halted = false)
    (placed : At H s.pc (code s.pc)) {j : ℕ} (hj : 7 ≤ j) (hz : z ∈ (run H j s).support) :
    s.time + p.size + (s.pc+9).size ≤ z.time := by
  have top : 257 < F := a.tapeHigh.trans ((Nat.le_add_right ..).trans a.fits)
  have atLoad : At H s.pc (TapeRAM.image (block loadOps) s.pc) := placed.first.first
  obtain ⟨span, _, pc, on, _⟩ := (load_ok (room N (height x) p top) a.toArgs).placed
    (s := s) live atLoad (Pilot.B.drawPlacement_end atLoad (by decide))
  let v := Pilot.B.drawExec loadOps s
  let u := constState v 21 0
  let t := testState 20 (s.pc+9) u
  have first : run H 5 s = PMF.pure v := span.run
  have fetch : H[v.pc]? = some (.const 21 0) := by
    rw [show v.pc = s.pc + 5 from pc]
    exact (placed 5 (by rw [code_length]; decide)).trans rfl
  have jump : H[u.pc]? = some (.jmpPos 20 (s.pc+9)) := by
    change H[v.pc+1]? = _
    rw [show v.pc = s.pc + 5 from pc]
    exact (placed 6 (by rw [code_length]; decide)).trans rfl
  have six : run H 6 s = PMF.pure u := by
    rw [show 6 = 5+1 from rfl, run_add, first, PMF.pure_bind, run_one, step_const _ _ _ _ on fetch]
  have seven : run H 7 s = PMF.pure t := by
    rw [show 7 = 6+1 from rfl, run_add, six, PMF.pure_bind]
    exact test_run rfl jump
  rw [← Nat.add_sub_of_le hj, run_add, seven, PMF.pure_bind] at hz
  have prev : s.time + p.size ≤ v.time := copy_price a.toArgs
  have inc : v.time ≤ u.time := Nat.le_add_right _ _
  have test : u.time + (s.pc+9).size ≤ t.time := by
    change u.time + (s.pc+9).size ≤
      u.time + (1 + addressBits 20 + addressBits (s.pc+9) + bits (u.mem 20))
    exact Nat.add_le_add_left ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) _
  exact ((Nat.add_le_add_right (prev.trans inc) _).trans test).trans
    (FasterSVP.RAM.run_time_mono _ _ _ _ hz)

theorem Run.clock_range (e : Run H s x base dst tape p F ret)
    (r : Ticket (Walk.multiplierBits N (height x))) :
    s.time + p.size + (s.pc+9).size ≤ (ret r).time ∧
    (ret r).time ≤ s.time + coefficient p s.pc * sizeParam (height x) (padSize N (height x)) F ^ 3 :=
  ⟨address_charge e.input e.live e.placed (by rw [ticks_eq]; omega)
      (e.call.physical (numberLaw_mem r)),
    (e.returned r).clock.trans (Nat.add_le_add_left (time_le_fixed ..) _)⟩

#print axioms Resources.fixed
#print axioms Resources.placed
#print axioms address_charge
#print axioms Run.clock_range

end CVPRelease.WalkInit
