import ExactCVP.ReleasePickLoopUnique

/-! # Widths of tested registers in the physical control flow

InstructionBounds does not constrain the value of a jump operand. Track
only the branch registers that must already have been initialized on a
path to the local PC. The certificate checks both edges of every jump.
-/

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
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)

/-- A small set of registers guaranteed to have been written by this point. -/
def ready (pc : ℕ) : List ℕ :=
  (if 6 ≤ pc ∧ pc ≤ 13 then [43] else []) ++
  (if pc = 8 ∨ 13 ≤ pc then [256] else []) ++
  (if 22 ≤ pc then [46] else []) ++
  (if 39 ≤ pc ∧ pc < 110 then [21] else []) ++
  (if pc = 55 ∨ pc = 86 then [28] else []) ++
  (if pc = 95 then [34] else []) ++
  (if pc = 100 then [49] else [])

def covered (available : List ℕ) (pc : ℕ) : Bool := (ready pc).all available.contains

/-- Only the actual opcode subset of this fragment is accepted. -/
def flow (pc : ℕ) : Instr → Bool
  | .jmpPos r t => (ready pc).contains r && covered (ready pc) (pc+1) && covered (ready pc) t &&
    decide (t ≤ 110)
  | .const d _ | .add d _ _ | .sub d _ _ | .mul d _ _ | .load d _ =>
    covered (d :: ready pc) (pc+1)
  | .store .. | .ediv .. | .emod .. | .randBit .. | .halt => false

def inspect : ℕ → Program → Bool
  | _, [] => true
  | pc, i :: tail => flow pc i && inspect (pc+1) tail

private theorem inspect_join {a b : Program} {pc : ℕ}
    (ha : inspect pc a = true) (hb : inspect (pc+a.length) b = true) :
    inspect pc (a ++ b) = true := by
  induction a generalizing pc with
  | nil => exact hb
  | cons i is ih =>
    rw [inspect, Bool.and_eq_true] at ha
    rw [List.cons_append, inspect, Bool.and_eq_true]
    refine ⟨ha.1, ih ha.2 ?_⟩
    rwa [List.length_cons, show pc+(is.length+1) = pc+1+is.length by omega] at hb

theorem flow_checked : inspect 0 (image text) = true := by
  change inspect 0 (fragment ctl (.seq (lowered prepare) (lowered candidates)) 0) = true
  rw [LinftySVP.Algorithm.Structured.fragment_seq]
  apply inspect_join rfl
  change inspect 25 (fragment ctl (.whilePos 46 (lowered visit)) 25) = true
  rw [LinftySVP.Algorithm.Structured.fragment_whilePos]
  apply inspect_join _ rfl
  apply inspect_join rfl
  change inspect 28 (fragment ctl (.seq (lowered (block nextOps)) (.seq (lowered PickScan.pair)
    (lowered select))) 28) = true
  rw [LinftySVP.Algorithm.Structured.fragment_seq, LinftySVP.Algorithm.Structured.fragment_seq]
  apply inspect_join rfl
  apply inspect_join _ rfl
  change inspect 31 (fragment ctl (lowered PickScan.pair) 31) = true
  rfl

variable {pc base j k T L r : ℕ} {i : Instr} {P : Program} {entry z x : State} {W : Window}
  {q : ℕ → State} {op : ℕ → Instr}

private theorem inspect_get (ok : inspect base P = true) (hit : P[pc]? = some i) :
    flow (base+pc) i = true := by
  induction P generalizing pc base with
  | nil => cases hit
  | cons a tail ih =>
    rw [inspect, Bool.and_eq_true] at ok
    cases pc with
    | zero =>
      obtain rfl : a = i := Option.some.inj hit
      exact ok.1
    | succ pc =>
      rw [show base + pc.succ = base+1+pc by omega]
      exact ih ok.2 (pc := pc) hit

theorem source_instruction (e : Execution W text writes P entry z k T L)
    (code : At P entry.pc (fragment ctl (lowered text) entry.pc))
    (tr : PriceTrace P entry z k q op) (hj : j < k) :
    let pc := (q j).pc - entry.pc
    (q j).pc = entry.pc + pc ∧ ∃ a, op j = relocate entry.pc a ∧ flow pc a = true := by
  intro pc
  obtain ⟨_, start, stop⟩ := e.inside hj (tr.support hj.le)
  rw [e.pc] at stop
  have pos : (q j).pc = entry.pc + pc := by unfold pc; omega
  have bound : pc < (image text).length := by
    rw [image, LinftySVP.Algorithm.Structured.fragment_length]
    omega
  rw [image_at] at code
  have hit := code pc (by simpa using bound)
  rw [← pos, tr.fetch _ hj, List.getElem?_map, List.getElem?_eq_getElem bound] at hit
  have ok := inspect_get flow_checked (List.getElem?_eq_getElem bound)
  rw [Nat.zero_add] at ok
  exact ⟨pos, _, Option.some.inj hit, ok⟩

private theorem covered_mem {regs : List ℕ} (ok : covered regs pc = true)
    (hr : r ∈ ready pc) : r ∈ regs :=
  List.contains_iff_mem.mp (List.all_eq_true.mp ok r hr)

theorem flow_step (pos : x.pc = base+pc) (ok : flow pc i = true)
    (hr : r ∈ ready ((deterministicState x (relocate base i)).pc-base)) :
    r ∈ ready pc ∨ writeTarget x.mem (relocate base i) = some r := by
  have next : x.pc+1-base = pc+1 := by omega
  cases i with
  | jmpPos a t =>
    rw [flow, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ok
    simp only [deterministicState, FasterSVP.RAM.State.advance,
      FasterSVP.RAM.Instr.exec, relocate] at hr
    left
    split at hr
    · rw [Nat.add_sub_cancel_left] at hr
      exact covered_mem ok.1.2 hr
    · rw [next] at hr
      exact covered_mem ok.1.1.2 hr
  | const d _ | add d _ _ | sub d _ _ | mul d _ _ | load d _ =>
    change r ∈ ready (x.pc+1-base) at hr
    rw [next] at hr
    change covered (d :: ready pc) (pc+1) = true at ok
    rcases List.mem_cons.mp (covered_mem ok hr) with rfl | old
    · exact .inr rfl
    · exact .inl old
  | _ => cases ok

#print axioms flow_checked
#print axioms source_instruction
#print axioms flow_step

end CVPRelease.PickLoop
