import ExactCVP.ReleasePickLoopSchedule

/-! # The only possible approach to the shared pair entry -/

namespace CVPRelease.PickLoop

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open CVP.Parameters (ell)
open PickScan
open ExpLoop (Exact)

open LinftySVP.Algorithm (deterministicState)
open GaussRAM (PriceTrace relocate)
open CenterRAM (image image_at)

/-- No jump targets the last two update instructions or the start of
the pair kernel. They must be reached by consecutive advances. -/
def approach : Instr → Bool
  | .jmpPos _ t => decide (t ≤ 28 ∨ 31 < t)
  | .halt | .randBit .. => false
  | _ => true

theorem jumps_checked : (image text).all approach = true := by
  change (fragment ctl (.seq (lowered prepare) (lowered candidates)) 0).all approach = true
  rw [LinftySVP.Algorithm.Structured.fragment_seq, List.all_append, Bool.and_eq_true]
  refine ⟨rfl, ?_⟩
  change (fragment ctl (.whilePos 46 (lowered visit)) 25).all approach = true
  rw [LinftySVP.Algorithm.Structured.fragment_whilePos, List.all_append, List.all_append,
    Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨rfl, ?_⟩, rfl⟩
  change (fragment ctl (.seq (lowered (block nextOps)) (.seq (lowered PickScan.pair)
    (lowered select))) 28).all approach = true
  rw [LinftySVP.Algorithm.Structured.fragment_seq, LinftySVP.Algorithm.Structured.fragment_seq,
    List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨rfl, ?_, rfl⟩
  change (fragment ctl (lowered PickScan.pair) 31).all approach = true
  rfl

variable {entry z x : State} {P : Program} {k T L t : ℕ} {W : Window}
  {q : ℕ → State} {op : ℕ → Instr}

private theorem advance {b : ℕ} {i : Instr} (ok : approach i = true)
    (lo : b+29 ≤ (deterministicState x (relocate b i)).pc)
    (hi : (deterministicState x (relocate b i)).pc ≤ b+31) :
    (deterministicState x (relocate b i)).pc = x.pc+1 := by
  cases i <;> try first | rfl | contradiction
  simp only [approach, decide_eq_true_eq] at ok
  simp only [deterministicState, FasterSVP.RAM.State.advance,
    FasterSVP.RAM.Instr.exec, relocate] at lo hi ⊢
  split_ifs at * <;> omega

private theorem step_back (e : Execution W text writes P entry z k T L)
    (c : At P entry.pc (fragment ctl (lowered text) entry.pc))
    (tr : PriceTrace P entry z k q op) (ht : t < k)
    (lo : entry.pc+29 ≤ (q (t+1)).pc) (hi : (q (t+1)).pc ≤ entry.pc+31) :
    (q (t+1)).pc = (q t).pc+1 := by
  obtain ⟨_, start, stop⟩ := e.inside ht (tr.support ht.le)
  rw [e.pc] at stop
  let j := (q t).pc - entry.pc
  have hj : j < (fragment ctl (lowered text) entry.pc).length := by
    rw [LinftySVP.Algorithm.Structured.fragment_length]
    unfold j
    omega
  have hit := c j hj
  rw [show entry.pc+j = (q t).pc by unfold j; omega, tr.fetch _ ht] at hit
  have mem := List.mem_of_getElem? hit.symm
  rw [image_at, List.mem_map] at mem
  obtain ⟨i, member, eq⟩ := mem
  rw [tr.next _ ht, ← eq] at lo hi ⊢
  exact advance (List.all_eq_true.mp jumps_checked i member) lo hi

/-- If the pair site is reached at t, the preceding three instruction
addresses are forced, even for placements inside larger programs. -/
theorem approach_site (e : Execution W text writes P entry z k T L)
    (c : At P entry.pc (fragment ctl (lowered text) entry.pc))
    (tr : PriceTrace P entry z k q op) (ht : t ≤ k) (site : (q t).pc = entry.pc+31) :
    3 ≤ t ∧ (q (t-1)).pc = entry.pc+30 ∧ (q (t-2)).pc = entry.pc+29 ∧
      (q (t-3)).pc = entry.pc+28 := by
  have start : (q 0).pc = entry.pc := by rw [tr.start]
  have prev (j : ℕ) (bound : j ≤ k) (lo : entry.pc+29 ≤ (q j).pc)
      (hi : (q j).pc ≤ entry.pc+31) : 1 ≤ j ∧ (q j).pc = (q (j-1)).pc+1 := by
    cases j with
    | zero => omega
    | succ j => exact ⟨Nat.succ_pos _, step_back e c tr bound lo hi⟩
  obtain ⟨h₁, p₁⟩ := prev t ht (by omega) (by omega)
  obtain ⟨h₂, p₂⟩ := prev (t-1) (by omega) (by omega) (by omega)
  rw [show t-1-1 = t-2 by omega] at p₂
  obtain ⟨h₃, p₃⟩ := prev (t-2) (by omega) (by omega) (by omega)
  rw [show t-2-1 = t-3 by omega] at p₃
  omega

#print axioms jumps_checked
#print axioms approach_site

end CVPRelease.PickLoop
