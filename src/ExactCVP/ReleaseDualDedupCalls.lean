import ExactCVP.ReleaseDualDedupCost

/-! # Actual host-program states at both autoDedup calls -/

namespace CVPRelease.DualDedup

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Split (IntTable)
open DedupPayload (autoDedup dataWidth autoTicksFor autoRate)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Edge (TableAt FitsTable)

variable {W : Window} {x y p F r m u n a k : ℕ} {s v z : Memory}
  {X Y : IntTable r m} {D : IntTable r 2}

variable {P : Program} {t q : State}

theorem cut {b c : Text} {E : Finset ℕ} (path : Edge.ExactRun W b s v k E)
    (mem : t.mem = s) (live : t.halted = false)
    (code : At P t.pc (fragment ctl (lowered (.seq b c)) t.pc)) :
    ∃ z : State, z.mem = v ∧ z.pc = t.pc+(lowered b).size ∧ z.halted = false ∧
      run P k t = PMF.pure z ∧ At P z.pc (fragment ctl (lowered c) z.pc) := by
  obtain ⟨z, data, pc, running, spans⟩ := path.steps t mem
  exact ⟨z, data, pc, running live, (spans P live code.first _ le_rfl).run, pc ▸ code.second⟩

/-- Native execution of a call at its actual location. Both arrays, measured
width, duration, and footprint are attached to this particular pair of states. -/
structure Call (W : Window) (x p F : ℕ) {r m : ℕ} (X : IntTable r m)
    (D : IntTable r 2) (P : Program) (t q : State) (k : ℕ) : Prop where
  code : At P t.pc (DedupPayload.autoProgram t.pc)
  live : t.halted = false
  input : DedupPayload.AutoInput (bases x F r) p (payload F r m) X D t.mem
  path : Edge.ExactRun W autoDedup t.mem q.mem k
    (DedupPayload.autoWrites (bases x F r) (payload F r m) r m (kept X).length)
  physical : run P k t = PMF.pure q
  measured : q.mem 213 = (dataWidth X : ℤ)
  result : DedupPayload.Result t.mem (bases x F r) p (payload F r m) (dataWidth X) X D q.mem
  bound : k ≤ autoTicksFor r m (dataWidth X) (kept X).length

/-- Thirteen direct operations precede W', then fourteen more precede Z'.
The returned Z' call ends at the very same host state as the whole program.
The intermediate W' result has its own count in 22 before the handoff. -/
theorem Returned.calls (ret : Returned x y p F X Y D P t q k)
    (live : t.halted = false) (code : At P t.pc (program t.pc)) :
    let W := window F X Y D
    ∃ b c d i j, k = 13+i+14+j ∧
      run P 13 t = PMF.pure b ∧ b.pc = t.pc+13 ∧
      Call W x p F X D P b c i ∧ c.pc = t.pc+331 ∧
      c.mem 22 = ((kept X).length : ℤ) ∧ c.mem 234 = (advance F r m : ℤ) ∧
      run P 14 c = PMF.pure d ∧ d.pc = t.pc+345 ∧
      Call W y p (advance F r m) Y D P d q j := by
  obtain ⟨s₀, s₁, s₂, i₀, j₀, total, enter, left, swap, right⟩ := ret.trace.stages
  obtain ⟨w, i, li, makeW, inputW, bodyW, outW⟩ := left.call
  obtain ⟨z, j, rj, makeZ, inputZ, bodyZ, outZ⟩ := right.call
  obtain ⟨a₀, mem₀, pc₀, live₀, run₀, code₀⟩ := cut
    (c := .seq pass (.seq (block switchOps) pass)) enter rfl live code
  obtain ⟨b, memB, pcB, liveB, runB, codeB⟩ := cut
    (c := autoDedup) makeW mem₀ live₀ code₀.first
  have start : run P 13 t = PMF.pure b := by
    rw [show 13 = 6+7 from rfl, LinftySVP.Algorithm.run_add, run₀, PMF.pure_bind, runB]
  obtain ⟨c, memC, pcC, liveC, spans⟩ := bodyW.steps b memB
  have runC := (spans P liveB codeB _ le_rfl).run
  have codeC : At P c.pc (fragment ctl (lowered (.seq (block switchOps) pass)) c.pc) := by
    rw [pcC, pcB, Nat.add_assoc]
    exact code₀.second
  obtain ⟨a₁, mem₁, pc₁, live₁, run₁, code₁⟩ := cut (c := pass) swap memC (liveC liveB) codeC
  obtain ⟨d, memD, pcD, liveD, runD, codeD⟩ := cut (c := autoDedup) makeZ mem₁ live₁ code₁
  have between : run P 14 c = PMF.pure d := by
    rw [show 14 = 7+7 from rfl, LinftySVP.Algorithm.run_add, run₁, PMF.pure_bind, runD]
  have len : k = 13+i+14+j := by omega
  have last := ret.path
  rw [len, LinftySVP.Algorithm.run_add, LinftySVP.Algorithm.run_add,
    LinftySVP.Algorithm.run_add, start, PMF.pure_bind, runC, PMF.pure_bind, between,
    PMF.pure_bind] at last
  change a₀.pc = t.pc+6 at pc₀
  change b.pc = a₀.pc+7 at pcB
  change c.pc = b.pc+318 at pcC
  change a₁.pc = c.pc+7 at pc₁
  change d.pc = a₁.pc+7 at pcD
  have capW := left.bound
  have capZ := right.bound
  rw [li, passTicks] at capW
  rw [rj, passTicks] at capZ
  have doneW : Call (window F X Y D) x p F X D P b c i :=
    ⟨codeB, liveB, memB.symm ▸ inputW, by rw [memB, memC]; exact bodyW, runC,
      memC.symm ▸ left.measured, by rw [memB, memC]; exact outW, Nat.le_of_add_le_add_left capW⟩
  have doneZ : Call (window F X Y D) y p (advance F r m) Y D P d q j :=
    ⟨codeD, liveD, memD.symm ▸ inputZ, by rw [memD]; exact bodyZ, last, right.measured,
      by rw [memD]; exact outZ, Nat.le_of_add_le_add_left capZ⟩
  exact ⟨b, c, d, i, j, len, start, by omega, doneW, by omega, memC.symm ▸ left.ptr.count,
    memC.symm ▸ left.next, between, by omega, doneZ⟩

#print axioms cut
#print axioms Returned.calls

end CVPRelease.DualDedup
