import ExactCVP.ReleaseWindowStepBudget

/-! # Initialization of every branch operand, including transfer jumps -/

namespace CVPRelease.WindowStep

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Random (bits_mul_le)
open CVPBase
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized diagonals predecessors denominator)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction Represents Arrays pivots power fourth scaled)
open ExpLoop (Exact)


open GaussRAM (PriceTrace relocate)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)
open LinftySVP.Algorithm (deterministicState)

/-- A set of already written registers at each instruction boundary.
No register needs to be initialized by the caller for branch control. -/
def known (pc : ℕ) : List ℕ :=
  if pc < 15 then [] else if pc < 125 then PickLoop.ready (pc-15)
  else if pc = 126 then [58] else if pc = 149 then [66]
  else if pc = 129 ∨ pc = 151 then [256] else []

def covers (available : List ℕ) (pc : ℕ) :=
  (known pc).all available.contains

def validEdge (pc : ℕ) : Instr → Bool
  | .jmpPos r t => (known pc).contains r && covers (known pc) (pc+1) &&
      covers (known pc) t && decide (t ≤ 154)
  | .const r _ | .add r _ _ | .sub r _ _ | .mul r _ _ | .load r _ =>
      covers (r :: known pc) (pc+1)
  | _ => false

def inspect : ℕ → Program → Bool
  | _, [] => true
  | pc, op :: rest => validEdge pc op && inspect (pc+1) rest

variable {pc base k j T L r : ℕ} {i : Instr} {P : Program} {entry z x : State}
  {W : Window} {q : ℕ → State} {op : ℕ → Instr}

private theorem join {a b : Program} (ha : inspect pc a = true)
    (hb : inspect (pc+a.length) b = true) : inspect pc (a++b) = true := by
  induction a generalizing pc with
  | nil => exact hb
  | cons v vs ih =>
    rw [inspect, Bool.and_eq_true] at ha
    rw [List.cons_append, inspect, Bool.and_eq_true]
    apply And.intro ha.1
    apply ih ha.2
    rwa [List.length_cons, show pc + (vs.length + 1) = pc+1+vs.length by omega] at hb

theorem checked_edges : inspect 0 (CenterRAM.image text) = true := by
  change inspect 0 (program 0) = true
  rw [image]
  apply join
  · apply join rfl
    change inspect 15 (fragment ctl (.seq (lowered PickLoop.prepare)
      (lowered PickLoop.candidates)) 15) = true
    rw [LinftySVP.Algorithm.Structured.fragment_seq]
    apply join rfl
    change inspect 40 (fragment ctl (.whilePos 46 (lowered PickLoop.visit)) 40) = true
    rw [LinftySVP.Algorithm.Structured.fragment_whilePos]
    apply join _ rfl
    apply join rfl
    change inspect 43 (fragment ctl (.seq (lowered (block PickLoop.nextOps))
      (.seq (lowered PickScan.pair) (lowered PickLoop.select))) 43) = true
    rw [LinftySVP.Algorithm.Structured.fragment_seq, LinftySVP.Algorithm.Structured.fragment_seq]
    apply join rfl
    apply join _ rfl
    change inspect 46 (fragment ctl (lowered PickScan.pair) 46) = true
    rfl
  · rw [List.length_append, PickLoop.program_length,
      LinftySVP.Algorithm.Structured.fragment_length]
    change inspect 125 (fragment ctl (lowered handoff) 125) = true
    rfl

private theorem get_edge (ok : inspect base P = true) (h : P[pc]? = some i) :
    validEdge (base+pc) i = true := by
  induction P generalizing base pc with
  | nil => cases h
  | cons a rest ih =>
    rw [inspect, Bool.and_eq_true] at ok
    cases pc with
    | zero =>
      obtain rfl : a = i := Option.some.inj h
      exact ok.1
    | succ pc =>
      rw [show base + pc.succ = base+1+pc by omega]
      exact ih ok.2 (pc := pc) h

theorem fetched_edge (e : PickScan.Execution W text writes P entry z k T L)
    (code : At P entry.pc (program entry.pc)) (tr : PriceTrace P entry z k q op) (hj : j < k) :
    let pc := (q j).pc - entry.pc
    (q j).pc = entry.pc + pc ∧ ∃ a, op j = relocate entry.pc a ∧ validEdge pc a = true := by
  intro pc
  obtain ⟨_, lo, hi⟩ := e.inside hj (tr.support hj.le)
  rw [e.pc, text_size] at hi
  have pos : (q j).pc = entry.pc + pc := by unfold pc; omega
  have lt : pc < (CenterRAM.image text).length := by
    rw [CenterRAM.image, LinftySVP.Algorithm.Structured.fragment_length, text_size]
    omega
  rw [program, CenterRAM.image_at] at code
  have hit := code pc (by simpa using lt)
  rw [← pos, tr.fetch _ hj, List.getElem?_map, List.getElem?_eq_getElem lt] at hit
  have ok := get_edge checked_edges (List.getElem?_eq_getElem lt)
  rw [Nat.zero_add] at ok
  exact ⟨pos, _, Option.some.inj hit, ok⟩

private theorem inherited {regs : List ℕ} (ok : covers regs pc = true)
    (hr : r ∈ known pc) : r ∈ regs :=
  List.contains_iff_mem.mp (List.all_eq_true.mp ok r hr)

theorem known_step (pos : x.pc = base+pc) (ok : validEdge pc i = true)
    (hr : r ∈ known ((deterministicState x (relocate base i)).pc-base)) :
    r ∈ known pc ∨ writeTarget x.mem (relocate base i) = some r := by
  have next : x.pc+1-base = pc+1 := by omega
  cases i with
  | jmpPos a t =>
    rw [validEdge, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ok
    simp only [deterministicState, FasterSVP.RAM.State.advance,
      FasterSVP.RAM.Instr.exec, relocate] at hr
    left
    split at hr
    · rw [Nat.add_sub_cancel_left] at hr
      exact inherited ok.1.2 hr
    · rw [next] at hr
      exact inherited ok.1.1.2 hr
  | const d _ | add d _ _ | sub d _ _ | mul d _ _ | load d _ =>
    change r ∈ known (x.pc+1-base) at hr
    rw [next] at hr
    change covers (d :: known pc) (pc+1) = true at ok
    rcases List.mem_cons.mp (inherited ok hr) with rfl | old
    · exact .inr rfl
    · exact .inl old
  | _ => cases ok

#print axioms checked_edges
#print axioms fetched_edge
#print axioms known_step

end CVPRelease.WindowStep
