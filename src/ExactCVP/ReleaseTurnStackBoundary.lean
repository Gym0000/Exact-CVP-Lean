import ExactCVP.ReleaseTurnStackGuest

/-! # Closed boundary executions and register exclusions -/

namespace CVPRelease.TurnStack

open LinftySVP.Algorithm (Program State Memory run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg Checked)

open CVPRelease.Flow (Exit Segment)
open FlagImage (Stage)
open Spec (Coeff)
open OrientFork (Resident)

open scoped RSA.Machine.Primitives

namespace Boundary

def test := switchCall outer (block guest)

variable {P : Program} {s : State}

theorem test_size : (lowered test).size = 297 := by
  rw [test, switchCall, call_size, adapt_size, size, counts.2.2.1]
  rfl

/-- A 297-tick execution at the lowest frontier. The observations at ticks 151
and 158 witness temporary corruption and the guest exit before recovery. -/
theorem clobber (entry : Entry 265 s.mem) (live : s.halted = false)
    (site : At P s.pc (code test s.pc)) :
    ∃ t, run P 297 s = PMF.pure t ∧ t.pc = s.pc+297 ∧ t.halted = false ∧
      Resumed 265 outer s.mem answer t.mem ∧ t.mem 217 = 309 ∧ t.mem 225 = 310 ∧
      t.mem 309 = -41 ∧ t.mem 212 = 310 ∧ Guest.Clean 310 t.mem ∧
      (∀ w ∈ (run P 151 s).support, w.mem 308 = -91 ∧ w.mem 129 = -3) ∧
      ∃ b, run P 158 s = PMF.pure b ∧ b.mem 257 = -91 ∧ b.mem 212 = -7 ∧
        b.mem 105 = 0 ∧ b.mem 245 = 0 ∧ b.mem 308 = 265 ∧
        t.time ≤ s.time + (cost 308 (width outer s.mem) 134 + cost 309 0 2 +
          cost 309 (addressBits 265) 5 + cost 310 10 17 + cost 309 (addressBits 265) 5 +
          cost 308 (max (width outer s.mem) (addressBits 310)) 134) := by
  unfold test switchCall call at site
  obtain ⟨pushSite, center, popSite⟩ := split_site site
  obtain ⟨a, pre, saved⟩ := push_placed outer_valid entry.high entry.cursor live pushSite
  rw [← pre.next] at center popSite
  have space := saved.entry entry.clean
  unfold code adapt at center
  have feedSite := center.first
  have mid := center.second
  rw [fixed] at feedSite
  rw [size] at mid
  obtain ⟨f, pass, cursor⟩ := feed_placed space pre.live feedSite
  rw [← pass.next] at mid
  obtain ⟨before, here, after⟩ := split_site (body := block guest) (pre := backup) (post := recover) mid
  obtain ⟨z, start, back⟩ := backup_placed space.high cursor pass.live before
  rw [← start.next] at here after
  have topEq : top 265 outer = 308 := rfl
  have a257 : f.mem 257 = 265 := (pass.frame _ (by decide)).trans saved.anchor
  have clean : Guest.Clean (top 265 outer) f.mem := by
    intro i hi
    rw [topEq] at hi
    exact (pass.frame i (by simp; omega)).trans (space.clean i hi)
  have hand : Handoff P 265 outer s z :=
    ⟨⟨a, f, pre, saved, pass, cursor, start, back⟩, back.clean clean⟩
  obtain ⟨b, body, g, dead, junk, one, two, ptr, tail, data, temp⟩ := guest_placed hand here
  rw [← g.pc] at after
  obtain ⟨u, finishPay, link, keep, row, stop, ready⟩ := recover_placed back g.result g.live after
  have output := ready g.row
  have returned : Returned (top 265 outer) a.mem answer u.mem := by
    refine ⟨⟨link.trans (pass.frame _ (by decide)), fun i lo lt => ?_⟩, output.row⟩
    exact (output.prior i lo lt).trans (pass.frame _ (by simp; omega))
  have upc : u.pc = finish (adapt (block guest)) a.pc := by
    rw [finishPay.next, g.pc, start.next, pass.next, finish, finish, adapt_size, size]
    rfl
  rw [← upc] at popSite
  obtain ⟨t, last, out, result⟩ := pop_placed outer_valid saved returned finishPay.live popSite
  have full : run P 158 s = PMF.pure b := by
    rw [show 158 = (pushOps outer).length + (feed.length + (backup.length + guest.length)) by
      rw [push_length, counts.2.2.1]; rfl]
    rw [pre.resume, pass.resume, start.resume, body.run_eq]
  obtain ⟨first, next, same⟩ := out.outputs outer_valid
  have ret := next.trans (stop.trans tail)
  refine ⟨t, ?_, ?_, last.live, result, first.trans (row.trans ptr), ret,
    (same 309 (by decide)).trans ((keep 309 (by decide)).trans data), result.cursor.trans ret,
    ?_, ?_, b, full, dead, junk, one, two, (g.result.cell back).trans a257, ?_⟩
  · rw [show 297 = 158 + (recover.length + (popOps outer).length) by
      rw [pop_length, counts.2.2.1]; rfl]
    rw [run_add, full, PMF.pure_bind, finishPay.resume, last.run_eq]
  · rw [last.next, upc, pre.next, finish, adapt_size, size, push_length, pop_length, counts.2.2.1]
    rfl
  · obtain ⟨_, T, _, eq, _, _, _, _, clean⟩ := result.row.pointer
    have h : T = 310 := Int.natCast_inj.mp (eq.symm.trans ret)
    exact h ▸ clean
  · rw [show 151 = (pushOps outer).length + (feed.length + (backup.length + 10)) by
      rw [push_length, counts.2.2.1]; rfl]
    rw [pre.resume, pass.resume, start.resume]
    exact temp
  · have c₁ := pre.time
    have c₂ := pass.time
    have c₃ := start.time
    have c₄ := body.time
    have c₅ := finishPay.time
    have c₆ := last.time
    rw [a257] at c₃ c₅
    rw [stop, tail] at c₆
    exact (c₆.trans (Nat.add_le_add_right (c₅.trans (Nat.add_le_add_right
      (c₄.trans (Nat.add_le_add_right (c₃.trans (Nat.add_le_add_right
        (c₂.trans (Nat.add_le_add_right c₁ _)) _)) _)) _)) _)).trans_eq (by
          simp only [Nat.add_assoc]; rfl)

def host : Program := [.halt] ++ code test 1 ++ [.halt]

noncomputable def start (parent : ℤ) : State :=
  let m := Finsupp.single 257 parent + Finsupp.single 212 265 + Finsupp.single 105 (-13) +
    Finsupp.single 245 17 + Finsupp.single 20 987654321 + Finsupp.single 21 (-67)
  ⟨1, m, false, 73, LinftySVP.Algorithm.space m⟩

theorem signed (parent : ℤ) :
    ∃ t, run host 297 (start parent) = PMF.pure t ∧ t.pc = 298 ∧ t.halted = false ∧
      t.mem 257 = parent ∧ t.mem 105 = -13 ∧ t.mem 245 = 17 ∧
      t.mem 217 = 309 ∧ t.mem 309 = -41 ∧ t.mem 225 = 310 ∧ t.mem 212 = 310 ∧
      Guest.Clean 310 t.mem := by
  have entry : Entry 265 (start parent).mem := by
    refine ⟨by decide, by simp [start], ?_⟩
    intro i hi
    simp [start, show 257 ≠ i by omega, show 212 ≠ i by omega,
      show 105 ≠ i by omega, show 245 ≠ i by omega, show 20 ≠ i by omega, show 21 ≠ i by omega]
  have site : At host (start parent).pc (code test (start parent).pc) :=
    installed [.halt] [.halt] test
  obtain ⟨t, path, pc, live, h, ptr, stop, row, front, clean, _⟩ := clobber entry rfl site
  refine ⟨t, path, pc, live, ?_, ?_, ?_, ptr, row, stop, front, clean⟩
  · rw [h.anchor]; simp [start]
  · rw [h.reg (i := 105) (by decide)]; simp [start]
  · rw [h.reg (i := 245) (by decide)]; simp [start]

theorem exclusions : ¬ Valid [r[105], r[105]] ∧ ¬ Valid [r[20]] ∧ ¬ Valid [r[21]] ∧
    ¬ Valid [r[22]] ∧ ¬ Valid [r[212]] ∧ ¬ Valid [r[217]] ∧ ¬ Valid [r[225]] := by
  simp [Valid, Spill.Valid, ptr]

#print axioms test
#print axioms host
#print axioms test_size
#print axioms clobber
#print axioms signed
#print axioms exclusions

end Boundary
end CVPRelease.TurnStack
