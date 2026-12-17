import ExactCVP.ReleaseDebitTests

/-! # Physical composition tests for the online interface -/

namespace CVPRelease.Debit

open CVP.BlockSearch BudgetGate
open CVP.Parameters (Schedule)
open TileCount (Rows volume side countBits)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {P : Program} {s : State}

namespace Tests

def three : Text := .seq program (.seq program program)

def immediate : Link := fun _ a b => a = b

/-- Repeated pairs are distinct groups. Credit 33 pays two charges of 16,
leaving one. The third fails, and the fourth would cost zero but is never
visited. The three fragments are consecutive at any entry PC in one program. -/
theorem two_paid_then_stop (input : Input sched 10 2 (3,1) 33 s.mem)
    (live : s.halted = false) (placed : At P s.pc (fragment ctl (lowered three) s.pc)) :
    ∃ (events : List Event) (z : State),
      Trace P sched 10 2 immediate s 33 [(3,1),(3,1),(3,1),(0,9)]
        events [(3,1),(3,1)] [(3,1),(0,9)] z ∧
      events.map Event.credit = [33,17,1] ∧ events.map Event.debit = [16,16,0] ∧
      run P (events.map Event.ticks).sum s = PMF.pure z ∧
      z.pc = s.pc + 126 ∧ z.mem 135 = 1 ∧ z.mem 136 = 0 ∧ z.mem 137 = 16 ∧
      z.mem 22 = 1 ∧ z.mem 235 = 3 := by
  unfold three at placed
  obtain ⟨k, a, ha, pa, la, ra, sa, wa, fa, ba, ta⟩ :=
    program_placed input live placed.first
  let e₁ : Event := ⟨(3,1),33,s,a,k⟩
  have va : e₁.Valid P sched 10 2 :=
    ⟨live, placed.first, ha, pa, la, ra, sa, wa, fa, ba, ta⟩
  have first := ha.result.paid (by decide)
  have ia : Input sched 10 2 (3,1) 17 a.mem := ha.next_input
  have aa : At P a.pc (fragment ctl (lowered (.seq program program)) a.pc) := by
    rw [pa]
    exact placed.second
  obtain ⟨l, b, hb, pb, lb, rb, sb, wb, fb, bb, tb⟩ := program_placed ia la aa.first
  let e₂ : Event := ⟨(3,1),17,a,b,l⟩
  have vb : e₂.Valid P sched 10 2 :=
    ⟨la, aa.first, hb, pb, lb, rb, sb, wb, fb, bb, tb⟩
  have second := hb.result.paid (by decide)
  have ib : Input sched 10 2 (3,1) 1 b.mem := hb.next_input
  have ab : At P b.pc (fragment ctl (lowered program) b.pc) := by
    rw [pb]
    exact aa.second
  obtain ⟨t, z, hz, pz, lz, rz, sz, wz, fz, bz, tz⟩ := program_placed ib lb ab
  let e₃ : Event := ⟨(3,1),1,b,z,t⟩
  have vz : e₃.Valid P sched 10 2 :=
    ⟨lb, ab, hz, pz, lz, rz, sz, wz, fz, bz, tz⟩
  obtain ⟨stop, left, _⟩ := hz.result.rejected (by decide)
  have path : Trace P sched 10 2 immediate s 33 [(3,1),(3,1),(3,1),(0,9)]
      [e₁,e₂,e₃] [(3,1),(3,1)] [(3,1),(0,9)] z := by
    refine Trace.paid input.credit rfl va first.1 ?_
    rw [show e₁.credit - charge sched 10 2 e₁.row = 17 by
      change 33 - charge sched 10 2 (3,1) = 17
      decide]
    refine Trace.paid ia.credit rfl vb second.1 ?_
    rw [show e₂.credit - charge sched 10 2 e₂.row = 1 by
      change 17 - charge sched 10 2 (3,1) = 1
      decide]
    exact Trace.abort ib.credit rfl vz stop
  refine ⟨[e₁,e₂,e₃], z, path, rfl, ?_, ?_, by omega, left, stop, hz.result.cost.trans
    (by decide), hz.next_input.diff, hz.next_input.mid⟩
  · simp only [List.map_cons, List.map_nil, Event.debit, e₁, e₂, e₃, first.1, second.1,
      stop, ha.result.cost, hb.result.cost]
    rfl
  · change run P (k+(l+(t+0))) s = PMF.pure z
    rw [Nat.add_zero, run_add, ra, PMF.pure_bind, run_add, rb, PMF.pure_bind, rz]

/-- The concrete bank-only rejection has no caller obligations at all. -/
theorem first_declines {link : Link} (xs : Rows)
    (init : Initialized (BudgetGate.Tests.request 0 0 0 513) s.mem) :
    Online P (BudgetGate.Tests.request 0 0 0 513) link s xs [] [] xs s ∧
    s.mem 212 = -1 ∧ s.mem 135 = 0 ∧ s.mem 136 = 0 := by
  have off : (BudgetGate.Tests.request 0 0 0 513).pass = false := by decide
  exact ⟨⟨init, fun _ => ⟨rfl,rfl,rfl,rfl⟩, by simp [off]⟩,
    init.balance.trans (by decide), init.credit.trans (by decide), init.flag.trans (by decide)⟩

theorem empty_at_limit {link : Link}
    (init : Initialized (BudgetGate.Tests.request 0 17 23 472) s.mem) :
    Online P (BudgetGate.Tests.request 0 17 23 472) link s [] [] [] [] s ∧
    s.mem 212 = 0 ∧ s.mem 135 = 0 ∧ s.mem 136 = 1 := by
  have onBit : (BudgetGate.Tests.request 0 17 23 472).pass = true := by decide
  exact ⟨⟨init, by simp [onBit], fun _ => .done init.credit⟩,
    init.balance.trans (by decide), init.credit.trans (by decide), init.flag.trans (by decide)⟩

#print axioms three
#print axioms two_paid_then_stop
#print axioms first_declines
#print axioms empty_at_limit

end Tests

end CVPRelease.Debit
