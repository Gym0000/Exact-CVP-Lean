import ExactCVP.ReleasePickScanCount

/-! # Load and branch clocks in arbitrary host text -/

namespace CVPRelease.PickScan

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

open GaussRAM (Counted)
open LinftySVP.Algorithm (run_add)

variable {m b H k j : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}
variable {P : Program} {entry z : State} {target clock : ℕ}

/-- An observation of the host at a specified fuel, including the
actual fetched instruction and the value about to be read. -/
def LoadAt (P : Program) (entry : State) (clock pc dst ptr addr : ℕ) (value : ℤ) : Prop :=
  ∃ v, run P clock entry = PMF.pure v ∧ v.pc = pc ∧ v.halted = false ∧
    P[v.pc]? = some (.load dst ptr) ∧ v.mem ptr = (addr : ℤ) ∧ v.mem addr = value

def Visit (P : Program) (entry : State) (clock pc : ℕ) (d : Arrays) (k : ℕ)
    (b : ℕ) (p x : Fraction) : Prop :=
  LoadAt P entry clock pc 26 24 (d.num k) x.num ∧
  LoadAt P entry (clock+2) (pc+2) 27 25 (d.den k) x.den ∧
  ∃ v, run P (clock+5) entry = PMF.pure v ∧ v.pc = pc+5 ∧ v.halted = false ∧
    P[v.pc]? = some (.jmpPos 28 (pc+10)) ∧ v.mem 28 = difference b p x

theorem Visit.prepend {x : Fraction} (path : run P j entry = PMF.pure z)
    (vis : Visit P z clock target d k b p x) : Visit P entry (j+clock) target d k b p x := by
  obtain ⟨⟨v, first, num⟩, ⟨w, second, den⟩, y, last, test⟩ := vis
  refine ⟨⟨v, ?_, num⟩, ⟨w, ?_, den⟩, y, ?_, test⟩
  · rw [run_add, path, PMF.pure_bind, first]
  · rw [Nat.add_assoc, run_add, path, PMF.pure_bind, second]
  · rw [Nat.add_assoc, run_add, path, PMF.pure_bind, last]

theorem test_visit (h : Input a d b p u) (sep : Apart d m scanWrites) (r : Fin m)
    (c : Cursor b p r.val j u) (pn : u 24 = (d.num r.val : ℤ))
    (pd : u 25 = (d.den r.val : ℤ)) (hm : entry.mem = u) (live : entry.halted = false)
    (code : At P entry.pc (fragment ctl (lowered (.seq (block testOps) branch)) entry.pc)) :
    Visit P entry 0 entry.pc d r.val b p (a r) := by
  let firstTwo : Ops := [.load r[26] r[24], .mul r[26] r[26] r[32]]
  have part : Counted (block firstTwo) u 2 (fun v => v = evalBlock firstTwo u) :=
    Counted.of_block firstTwo rfl rfl
  have sub : At P entry.pc (fragment ctl (lowered (block firstTwo)) entry.pc) := by
    intro i hi
    have lt : i < 2 := hi
    have get := code i (by change i < 11; omega)
    interval_cases i <;> exact get
  obtain ⟨v, path, pc, alive, after⟩ := part P entry hm live sub
  have pc2 : v.pc = entry.pc+2 := pc
  have all : Counted (block testOps) u 5 (fun v => v = evalBlock testOps u) :=
    Counted.of_block testOps rfl rfl
  obtain ⟨w, done, pc5, awake, last⟩ := all P entry hm live code.first
  have ne : d.den r.val ≠ 26 := fun e => sep.den r (e ▸ by decide)
  refine ⟨⟨entry, rfl, rfl, live, code 0 (by change 0 < 11; decide),
    hm ▸ pn, hm ▸ h.num r⟩, ⟨v, path, pc2, alive, ?_, ?_, ?_⟩,
    w, done, pc5, awake, ?_, ?_⟩
  · rw [pc2]
    exact code 2 (by change 2 < 11; decide)
  · simp [after, firstTwo, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, pd]
  · simp [after, firstTwo, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, ne, h.den]
  · rw [pc5]
    exact code 5 (by change 5 < 11; decide)
  · simp [last, testOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      pn, pd, c.bound, h.sd, h.num, h.den, ne, difference]

/-- After k successful iterations the next guard is fetched at exactly
the original loop PC and the next physical index is k. -/
theorem reach_guard (l : Layout W d m (scanWidth H)) (fit : scanBits a b p ≤ H)
    (sep : Apart d m scanWrites) (hx : ∀ j, Represents (a j) (xs j)) (hs : Represents p s)
    (h : Input a d b p entry.mem) (live : entry.halted = false)
    (code : At P entry.pc (fragment ctl (lowered scan) entry.pc))
    (hk : k ≤ (Pick.scan xs b s).val) :
    ∃ v, run P (6+17*k) entry = PMF.pure v ∧ v.pc = entry.pc+6 ∧ v.halted = false ∧
      Input a d b p v.mem ∧ Cursor b p k (m-k) v.mem := by
  induction k with
  | zero =>
    obtain ⟨u, path, out, fr, _⟩ := exact_block rfl (start_run l h fit)
    obtain ⟨v, mem, pc, awake, go⟩ := path entry rfl
    exact ⟨v, (go P live code.first _ le_rfl).run, pc, awake live, mem.symm ▸ h.frame sep fr,
      mem.symm ▸ out⟩
  | succ k ih =>
    obtain ⟨v, path, pc, alive, hv, c⟩ := ih (by omega)
    obtain ⟨bound, pass, _⟩ := scan_spec hx hs b
    let r : Fin m := ⟨k, by omega⟩
    have good := pass r hk
    have one := round_exact l fit sep hv r c
    simp only [roundSteps, ite_eq_left good] at one
    obtain ⟨w, round, out, fr, _⟩ := one
    have loopAt : At P v.pc (fragment ctl (.whilePos 21 (lowered body)) v.pc) := by
      rw [pc]
      exact code.second
    obtain ⟨head, _, atBody, edge⟩ := loopAt.whileParts
    let y := testState 21 (v.pc+3) v
    have on : 0 < v.mem 21 := by rw [c.left]; omega
    have atY : y.pc = v.pc+3 := by simp [y, LinftySVP.Algorithm.Structured.testState_pc, on]
    obtain ⟨z, mem, finish, awake, go⟩ := round y rfl
    have backAt : At P z.pc [.const ctl 1, .jmpPos ctl v.pc] := by
      rw [finish, atY]
      exact edge
    let back := transfer ctl v.pc z
    have memBack : back.mem = w.update ctl 1 := by rw [LinftySVP.Algorithm.Structured.transfer_mem, mem]
    have start : run P 1 v = PMF.pure y := LinftySVP.Layered.test_run alive head
    have move : run P 14 y = PMF.pure z := (go P rfl (atY.symm ▸ atBody) _ le_rfl).run
    refine ⟨back, ?_, (LinftySVP.Algorithm.Structured.transfer_pc ..).trans pc, rfl, ?_, ?_⟩
    · rw [show 6+17*(k+1) = 6+17*k+(1+(14+2)) by omega,
        run_add, path, PMF.pure_bind, run_add, start, PMF.pure_bind,
        run_add, move, PMF.pure_bind]
      exact run_transfer P _ _ _ (awake rfl) backAt
    · rw [memBack]
      exact hv.frame sep (fr.update (by decide) _)
    · rw [memBack]
      exact out.transfer

#print axioms test_visit
#print axioms reach_guard

end CVPRelease.PickScan
