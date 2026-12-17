import ExactCVP.ReleaseShortestRAMScan

/-! The selector rereads exactly the score table, once and in order. The
log records physical opcodes, including both branches of the zero test. -/

namespace CVPRelease.ShortestRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)
open ScoreRAM

open Chunks (blockLog indirect)

variable {W : Window} {s y : LinftySVP.Algorithm.Memory} {out w u k : ℕ} {f : Fin u → ℤ}

private theorem observed_on {r : Fin 256} {a b : Text} {l : Log} (on : 0 < s r.val)
    (obs : Observed a s l) : Observed (.ifPos r a b) s ([none] ++ l) := by
  intro P x mem live code
  obtain ⟨test, _, _, branch⟩ := LinftySVP.Algorithm.Structured.Returning.if_parts code
  rw [bank_address_zero] at test
  let v := testState r.val (x.pc+(lowered b).size+3) x
  have pc : v.pc = x.pc+(lowered b).size+3 := by simp [v, LinftySVP.Algorithm.Structured.testState_pc, mem, on]
  exact (Chunks.Follows.jump test).append (test_run live test)
    (obs P v mem rfl (pc.symm ▸ branch))

private theorem observed_off {r : Fin 256} {a b : Text} {l : Log} (off : ¬ 0 < s r.val)
    (step : Steps W b s y l.length) (obs : Observed b s l) :
    Observed (.ifPos r a b) s ([none] ++ (l ++ [none,none])) := by
  intro P x mem live code
  obtain ⟨test, arm, skip, _⟩ := LinftySVP.Algorithm.Structured.Returning.if_parts code
  rw [bank_address_zero] at test
  let v := testState r.val (x.pc+(lowered b).size+3) x
  have pc : v.pc = x.pc+1 := by simp [v, LinftySVP.Algorithm.Structured.testState_pc, mem, off]
  have place : At P v.pc (fragment ctl (lowered b) v.pc) := pc.symm ▸ arm
  obtain ⟨z, _, pos, running, span⟩ := step v mem
  have edge : At P z.pc [.const ctl 1,
      .jmpPos ctl (x.pc+(lowered b).size+3+(lowered a).size)] := by
    rw [pos, pc]
    exact skip
  exact (Chunks.Follows.jump test).append (test_run live test)
    ((obs P v mem rfl place).append (span P rfl place _ le_rfl).run
      (Chunks.Follows.transfer (running rfl) edge))

theorem gate_observed (room : ctl < W.hi) (s : LinftySVP.Algorithm.Memory) :
    Observed gate s [none,none,none,none] := by
  have imp : Observed improve s [none,none,none] := by
    by_cases on : 0 < s 37
    · exact observed_on (r := 37) (l := [none,none]) on
        (Observed.ops replaceOps (by simp [replaceOps, Named.Op.lower]) rfl)
    · exact observed_off (r := 37) (l := []) on (Steps.skip W s)
        (fun _ _ _ _ _ j hj => (Nat.not_lt_zero j hj).elim)
  by_cases on : 0 < s 36
  · exact observed_on (r := 36) on imp
  · have reg : 256 < W.hi := room
    have one : LinftySVP.Algorithm.bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
    have safe : safeBlock W refresh s := by
      simp [refresh, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction, operands, memoryAddresses, one]
      omega
    exact observed_off (r := 36) (l := [none]) on (Steps.block _ safe)
      (Observed.ops refresh (by simp [refresh, Named.Op.lower]) rfl)

def readLog (out : ℕ) (i : Fin u) (f : Fin u → ℤ) : Log :=
  [none,none,some (.read (out+i.val) (f i)),none,none,none,none,none,none]

def nextID (k : Fin (u-1)) : Fin u := ⟨u-(k.val+1), by omega⟩

def scanLog (out : ℕ) (hu : 0 < u) (f : Fin u → ℤ) : Log :=
  [none,none,some (.read out (f ⟨0,hu⟩)),none] ++
    loopLog (fun k : Fin (u-1) => readLog out (nextID k) f) (u-1) le_rfl

theorem scan_observed (hu : 0 < u) (high : 258 ≤ out) (finish : out+u ≤ W.hi)
    (h : Resident out f s) (fit : Fits w f) (width : w+1 ≤ (W.env 0).width) :
    Observed scanText s (scanLog out hu f) := by
  have room : ctl < W.hi := by change 256 < W.hi; omega
  obtain ⟨x, init, start⟩ := begin_scan hu high finish h fit width
  have first : Observed (block minInit) s [none,none,some (.read out (f ⟨0,hu⟩)),none] := by
    apply Observed.ops _ (by simp [minInit, Named.Op.lower])
    have val : s out = f ⟨0,hu⟩ := h.data ⟨0,hu⟩
    simp [minInit, blockLog, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval, indirect, Finsupp.update_apply,
      h.base, show out ≠ 32 by omega, show out ≠ 33 by omega, val]
  refine first.seq init rfl ?_
  apply Observed.countdown (I := fun k => Holding out f k (leader f hu (u-k)))
    (E := minWrites) (W := W) (ticks := 9) (fun _ => rfl) (fun _ _ inv => inv.count)
    (fun _ _ inv => inv.control high) (fun _ _ hk inv => scan_step hu high finish fit width hk inv)
    _ start
  intro k v inv
  let i := nextID k
  obtain ⟨a, read, _⟩ := probe (j := i) rfl k.isLt high finish inv fit width
  have obs : Observed (block compareOps) v
      [none,none,some (.read (out+i.val) (f i)),none,none] := by
    have diff : (u : ℤ) - (k.val+1 : ℤ) = (i.val : ℤ) := by dsimp [i,nextID]; omega
    have eff : ((out : ℤ)+i.val).toNat = out+i.val := by omega
    apply Observed.ops _ (by simp [compareOps, Named.Op.lower])
    simp [compareOps, blockLog, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval, indirect,
      Finsupp.update_apply, inv.resident.base, inv.resident.count, inv.count, diff, eff,
      show out+i.val ≠ 35 by omega, show out+i.val ≠ 36 by omega, inv.resident.data i]
  exact obs.seq read rfl (gate_observed room a)

theorem scan_traced (hu : 0 < u) (high : 258 ≤ out) (finish : out+u ≤ W.hi)
    (h : Resident out f s) (fit : Fits w f) (width : w+1 ≤ (W.env 0).width) :
    ∃ y, Traced W scanText s y (scanTicks u) minWrites (scanLog out hu f) ∧
      Holding out f 0 (leader f hu u) y := by
  obtain ⟨y, path, result⟩ := scan_exact hu high finish h fit width
  refine ⟨y, ⟨path, ?_, scan_observed hu high finish h fit width⟩, result⟩
  rw [scanLog, List.length_append, Edge.loopLog_length (ticks := 9) (fun _ => rfl)]
  rfl

#print axioms scan_traced

end CVPRelease.ShortestRAM
