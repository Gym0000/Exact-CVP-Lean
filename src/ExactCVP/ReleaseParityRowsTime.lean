import ExactCVP.ReleaseParityRowsCharge

/-! # The converter's exact charge in the caller program -/

namespace CVPRelease.ParityRows

open LinftySVP.Algorithm (Memory addressBits bits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives (coinFree)
open Edge (TableAt FitsTable ExactRun)
open Split (IntTable)
open Pilot

open LinftySVP.Algorithm (run_add)
open LabelMaterial (Returned)

variable {W : Window} {P : Program} {t v : State} {s : Memory}
  {b xp u n i w H L : ℕ} {X : IntTable u n}

/-- Only the source interval of the initial memory contributes to the price. -/
theorem charge_congr {z : Memory} (pc : ℕ) (eq : ∀ j < u*n, s (b+j) = z (b+j)) :
    charge pc b xp u n s = charge pc b xp u n z := by
  have same (a : ℕ) (ha : a ≤ u*n) : loopCharge (pc+3) b xp s a = loopCharge (pc+3) b xp z a := by
    induction a with
    | zero => rfl
    | succ a ih => rw [loopCharge, loopCharge, eq a ha, ih (by omega)]
  rw [charge, charge, same _ le_rfl]

/-- A backwards scan pays one test, one charged cell and a back edge per
word, plus the final failed test and the transfer to the return PC. -/
theorem loop_charge (l : Layout W b xp u n) (data : TableAt s b X)
    (fit : FitsTable w X) (wide : w ≤ (W.env 0).width)
    (hi : i ≤ u*n) (inv : Filling b xp X i t.mem) (live : t.halted = false)
    (code : At P t.pc (fragment ctl (.whilePos 20 (lowered (block cellOps))) t.pc))
    (path : run P (i*(7+3)+3) t = PMF.pure v) :
    v.time = t.time + loopCharge t.pc b xp s i := by
  induction i generalizing t with
  | zero =>
    obtain ⟨head, leave, _, _⟩ := code.whileParts
    let x := testState 20 (t.pc+3) t
    have off : ¬0 < t.mem 20 := by rw [inv.cursor.left]; simp
    have pc : x.pc = t.pc+1 := by simp [x, LinftySVP.Algorithm.Structured.testState_pc, off]
    have exitCode : At P x.pc [.const ctl 1, .jmpPos ctl (t.pc+12)] := by
      rw [pc]
      exact leave
    change run P (1+2) t = PMF.pure v at path
    rw [run_add, test_run live head, PMF.pure_bind] at path
    have runExit := run_transfer P ctl (t.pc+12) x rfl exitCode
    have eq := same_return (path.symm.trans runExit)
    have test : x.time = t.time + testCharge t.pc 0 := test_price inv.cursor.left
    rw [eq, transfer_price, test, loopCharge, Nat.add_assoc]
  | succ i ih =>
    obtain ⟨head, _, body, back⟩ := code.whileParts
    let x := testState 20 (t.pc+3) t
    have on : 0 < t.mem 20 := by rw [inv.cursor.left]; omega
    have pc : x.pc = t.pc+3 := by simp [x, LinftySVP.Algorithm.Structured.testState_pc, on]
    have inner : At P x.pc (fragment ctl (lowered (block cellOps)) x.pc) := pc.symm ▸ body
    obtain ⟨a, cell, next⟩ := inv.step l fit wide hi
    obtain ⟨y, mem, ypc, running, spans⟩ := cell.steps x rfl
    have runCell := (spans P rfl inner _ le_rfl).run
    have edge : At P y.pc [.const ctl 1, .jmpPos ctl t.pc] := by
      rw [ypc, pc]
      exact back
    let z := LinftySVP.Algorithm.Structured.transfer ctl t.pc y
    have runBack : run P 2 y = PMF.pure z := run_transfer P ctl t.pc y (running rfl) edge
    have zmem : z.mem = a.update ctl 1 := by rw [show z.mem = y.mem.update ctl 1 from rfl, mem]
    have zpc : z.pc = t.pc := LinftySVP.Algorithm.Structured.transfer_pc ..
    rw [show (i+1)*(7+3)+3 = 1+(7+(2+(i*(7+3)+3))) by omega,
      run_add, test_run live head, PMF.pure_bind] at path
    change run P (7+(2+(i*(7+3)+3))) x = PMF.pure v at path
    rw [run_add, runCell, PMF.pure_bind, run_add, runBack, PMF.pure_bind] at path
    have tail := ih (t := z) (by omega) (zmem.symm ▸ next.control l) rfl (zpc.symm ▸ code) path
    have test : x.time = t.time + testCharge t.pc (i+1) := test_price inv.cursor.left
    have word : t.mem (b+i) = s (b+i) :=
      (Edge.tableAt_iff_flat.mp inv.entry.data ⟨i,hi⟩).trans
        (Edge.tableAt_iff_flat.mp data ⟨i,hi⟩).symm
    have price : blockCharge cellOps x.mem = cellCharge b xp i (s (b+i)) :=
      cell_price (l.src.slot ⟨i, hi⟩).1 inv.entry.source inv.entry.dest inv.cursor word
    have mid := block_charge cellOps (by simp [cellOps, Named.Op.lower])
      (t := x) (v := y) rfl inner runCell
    have link : z.time = y.time + transferCharge t.pc := transfer_price _ _
    rw [tail, zpc, link, mid, test, price, loopCharge]
    omega

theorem time_eq (l : Layout W b xp u n) (d : Entry b xp X t.mem)
    (fit : FitsTable w X) (wide : width u n w ≤ (W.env 0).width)
    (live : t.halted = false) (code : At P t.pc (parityProgram t.pc))
    (path : run P (ticks u n) t = PMF.pure v) :
    v.time = t.time + charge t.pc b xp u n t.mem := by
  obtain ⟨_, init, start⟩ := start_exact l d wide
  obtain ⟨y, mem, ypc, running, spans⟩ := init.steps t rfl
  change At P t.pc (fragment ctl (.seq (lowered (block initOps))
    (.whilePos 20 (lowered (block cellOps)))) t.pc) at code
  have first := (spans P live code.first _ le_rfl).run
  have paid := block_charge initOps (by simp [initOps, Named.Op.lower]) (v := y) live code.first first
  rw [ticks, run_add, first, PMF.pure_bind] at path
  have ww : w ≤ (W.env 0).width := (le_max_right ..).trans wide
  have rest := loop_charge (t := y) l d.data fit ww le_rfl (mem.symm ▸ start) (running live)
    (ypc.symm ▸ code.second) path
  rw [rest, paid, setup_price d.rows d.columns, ypc, charge, Nat.add_assoc]
  rfl

/-- Exact ticks, exact charged time, and a uniform bound on that charge. -/
theorem paid (l : Layout (window H u n w) b xp u n) (d : Entry b xp X t.mem)
    (fit : FitsTable w X) (live : t.halted = false)
    (code : At P t.pc (parityProgram t.pc)) (limit : t.pc+15 ≤ L) :
    ∃ v, Returned (window H u n w) L P t v 15 (ticks u n) (writes xp u n) ∧
      Result b xp X t.mem v.mem ∧
      v.time = t.time + charge t.pc b xp u n t.mem ∧
      charge t.pc b xp u n t.mem ≤ bitCost H L u n w ∧
      Chunks.Follows P t (accessLog b xp X) ∧
      ∀ j ≤ ticks u n, ∀ y ∈ (run P j t).support,
        Frame xp u n t.mem y.mem ∧ Entry b xp X y.mem := by
  obtain ⟨v, ret, res, log, pre⟩ := parity_placed l d fit (window_wide ..) live code limit
  have eq := time_eq l d fit (window_wide ..) live code ret.result
  have bound := ret.time
  rw [eq, cost_eq] at bound
  exact ⟨v, ret, res, eq, Nat.le_of_add_le_add_left bound, log, pre⟩

#print axioms charge_congr
#print axioms loop_charge
#print axioms time_eq
#print axioms paid

end CVPRelease.ParityRows
