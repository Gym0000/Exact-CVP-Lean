import ExactCVP.ReleaseTapeRAMGrow

/-!
# Physical multiplier subroutine for the adaptive walk

Registers 200, 202 and 203 are read-only and contain the output base, side
and height. The width in 201 is computed on the same RAM before the draw.
-/

namespace CVPRelease.TapeRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

def multiplierWrites (p N h : ℕ) := widthWrites ∪ numberWrites p (Walk.multiplierBits N h)
def multiplierReads (p N h : ℕ) := widthReads ∪ numberReads p (Walk.multiplierBits N h)

structure MultiplierRun (w : Window) (P : LinftySVP.Algorithm.Program)
    (s : LinftySVP.Algorithm.State) (p N h : ℕ) (z : LinftySVP.Algorithm.State)
    (ret : Ticket (Walk.multiplierBits N h) → LinftySVP.Algorithm.State) : Prop where
  setup : Span w P.length P s z (widthTicks N h)
  pc : z.pc = s.pc + 22
  live : z.halted = false
  args : Args z.mem p (Walk.multiplierBits N h)
  placed : At P z.pc (image numberText z.pc)
  access : Accesses P s (widthTicks N h) widthReads widthWrites
  number : NumberRun w P z p (Walk.multiplierBits N h) ret
  call : Call w P s (multiplierTicks N h) 52 (multiplierWrites p N h)
    (numberLaw (Walk.multiplierBits N h)) ret
  reads : AtSteps P (multiplierTicks N h) s (Reads (multiplierReads p N h))

variable {P : LinftySVP.Algorithm.Program} {s z : LinftySVP.Algorithm.State}
  {m : LinftySVP.Algorithm.Memory} {w : Window} {p N h : ℕ}
  {ret : Ticket (Walk.multiplierBits N h) → LinftySVP.Algorithm.State}

theorem multiplier_run (high : 257 < p) (top : p + Walk.multiplierBits N h ≤ w.hi)
    (wide : Walk.multiplierBits N h ≤ w.width) (args : WalkArgs s.mem p N h)
    (live : s.halted = false) (placed : At P s.pc (image multiplierText s.pc)) :
    ∃ z ret, MultiplierRun w P s p N h z ret := by
  have lim : Limits w h (exponent (max N h)) := ⟨by omega, wide⟩
  obtain ⟨u, steps, ready, _, wr⟩ := width_exact lim args
  obtain ⟨z, zm, pc, zl, path⟩ := steps s rfl
  have atWidth : At P s.pc (image widthText s.pc) := placed.first
  have span := path P live atWidth P.length (Pilot.B.drawPlacement_end atWidth (by decide))
  have reads : AtSteps P (widthTicks N h) s (Reads widthReads) := by
    intro j hj v hv _ i fetch
    refine width_reads (Pilot.B.draw_local_fetch atWidth ?_ hj hv fetch)
    intro Q atQ y hy
    rw [(path Q live atQ _ le_rfl).run] at hy
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hy
    exact zl live
  have access : Accesses P s (widthTicks N h) widthReads widthWrites :=
    ⟨reads, wr P s rfl live atWidth⟩
  have atNum : At P z.pc (image numberText z.pc) := by
    rw [pc]
    exact placed.second
  have input : Args z.mem p (Walk.multiplierBits N h) := zm.symm ▸ ready
  obtain ⟨ret, number⟩ := number_run high top wide input (zl live) atNum
  refine ⟨z, ret, span, pc, zl live, input, atNum, access, number,
    number.call.prepend span pc access.2, ?_⟩
  refine atSteps_join span.run (access.mono Finset.subset_union_left (Finset.Subset.refl _)).1 ?_
  exact fun j hj v hv ok i fetch a ha =>
    Finset.mem_union_right _ (number.reads j hj v hv ok i fetch a ha)

theorem multiplier_prefixIn (high : 257 < p) (args : WalkArgs m p N h) :
    PrefixIn multiplierText m (multiplierTicks N h) (multiplierWrites p N h) := by
  rintro P s rfl live placed
  obtain ⟨_, _, path⟩ := multiplier_run (w := Draw.tightWindow p (Walk.multiplierBits N h) high)
    high le_rfl le_rfl args live placed
  exact path.call.writes

namespace MultiplierRun

variable (path : MultiplierRun w P s p N h z ret)
include path

theorem marginal :
    (run P (multiplierTicks N h) s).map (readTicket (Walk.multiplierBits N h)) =
      Walk.uniform (Nat.two_pow_pos (Walk.multiplierBits N h)) :=
  path.call.observe _ path.number.read

theorem register (a : Ticket (Walk.multiplierBits N h)) :
    (ret a).mem 20 = (a.val : ℤ) ∧ bits ((ret a).mem 20) ≤ Walk.multiplierBits N h ∧
    a.val < (CVP.Checks.AVW.Minimum.padSize N h)^10 * 2^(h+3) :=
  ⟨(path.number.result a).1, (path.number.result a).2,
    a.isLt.trans_eq (Walk.multiplier_count N h)⟩

theorem inputs (high : 257 < p) (args : WalkArgs s.mem p N h)
    (a : Ticket (Walk.multiplierBits N h)) : WalkArgs (ret a).mem p N h := by
  have fr := path.call.frame (numberLaw_mem a)
  have reg (i : ℕ) (hi : i = 200 ∨ i = 202 ∨ i = 203) : (ret a).mem i = s.mem i := by
    apply fr
    simp only [multiplierWrites, widthWrites, numberWrites, Draw.writes, descriptors,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]
    omega
  exact ⟨(reg _ (by decide)).trans args.base, (reg _ (by decide)).trans args.side,
    (reg _ (by decide)).trans args.height⟩

end MultiplierRun

/-- No caller-supplied capacity witness, padding exponent, length or random
bits are needed. This segment includes the deterministic width calculation. -/
theorem multiplier_segment (high : 257 < p) (args : WalkArgs s.mem p N h)
    (live : s.halted = false) (placed : At P s.pc (image multiplierText s.pc)) :
    let L := Walk.multiplierBits N h
    ∃ z ret, MultiplierRun (Draw.tightWindow p L high) P s p N h z ret ∧
      Flow.Segment P s (multiplierTicks N h)
        (exits (Walk.uniform (Nat.two_pow_pos L)) ret (multiplierTicks N h)) ∧
      (run P (multiplierTicks N h) s).map (readTicket L) = Walk.uniform (Nat.two_pow_pos L) ∧
      ∀ a, (ret a).mem 20 = (a.val : ℤ) ∧ bits ((ret a).mem 20) ≤ L ∧
        (ret a).time ≤ s.time + unitPrice L (addrWidth p L P.length) * (18*L+21) ∧
        (WellFormed s → (ret a).peak ≤ s.peak +
          2*(unitPrice L (addrWidth p L P.length) * (18*L+21))) := by
  intro L
  obtain ⟨z, ret, path⟩ := multiplier_run (w := Draw.tightWindow p L high)
    high le_rfl le_rfl args live placed
  refine ⟨z, ret, path, path.call.segment, path.marginal, fun a =>
    ⟨(path.register a).1, (path.register a).2.1, ?_, ?_⟩⟩
  · exact (path.call.time a).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (multiplier_ticks_le N h)) _)
  · intro hw
    exact (path.call.peak (numberLaw_mem a) hw).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (multiplier_ticks_le N h))) _)

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum

/-- Using the value in the physical register for the initial draw gives
exactly the signed-trial distribution, for every subsequent decision kernel.
This identity concerns only the interface to the rest of the walk. -/
theorem signed_initial_draw (hN : 0 < N) (A B C : Edge N)
    (K : Walk.Kernel (padSize N (height (encode A B C))))
    (high : 257 < p) (args : WalkArgs s.mem p N (height (encode A B C)))
    (live : s.halted = false) (placed : At P s.pc (image multiplierText s.pc)) :
    let x := encode A B C
    let H := height x
    ((run P (multiplierTicks N H) s).bind fun u =>
      (Walk.checked hN x (padSize N H) H (u.mem 20).toNat).eval K) =
        Walk.signedPMF hN A B C K := by
  intro x H
  obtain ⟨_, _, path, _⟩ := multiplier_segment high args live placed
  rw [path.call.law, PMF.bind_map]
  unfold Walk.signedPMF Walk.Experiment.eval
  apply congrArg (PMF.bind (numberLaw (Walk.multiplierBits N H)))
  funext a
  simp only [Function.comp_apply, (path.register a).1, Int.toNat_natCast]
  rfl

end CVPRelease.TapeRAM
