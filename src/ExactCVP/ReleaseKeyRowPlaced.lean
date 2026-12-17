import ExactCVP.ReleaseKeyRowRun

/-! # The actual execution in an arbitrary caller program -/

namespace CVPRelease.KeyRow

open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.CircleKeys
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {a : Request} {w : Window} {s u : Memory}

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

theorem text_size : (lowered text).size = 79 := rfl

/-- The caller may splice this fixed fragment at any initial program counter. -/
noncomputable abbrev code (pc : ℕ) : Program := fragment ctl (lowered text) pc

/-- Address width for the direct registers, arrays and all code locations
up to and including the return address. -/
def addrWidth (hi pc : ℕ) := addressBits (max hi (pc+79))

def operandWidth (a : Request) (hi pc : ℕ) := a.width + addrWidth hi pc + 2

/-- The charge is the machine's per-instruction price times the instruction bound. -/
def timeBound (a : Request) (hi pc : ℕ) :=
  (1 + 3 * addrWidth hi pc + (operandWidth a hi pc + 1)^2) * budget a.n a.m a.j

/-- Return state, cost and prefix guarantees for a concrete invocation. The
total operand width uses the required data width even in an oversized window. -/
structure Execution (a : Request) (hi : ℕ) (P : Program) (start stop : State) (k : ℕ) : Prop where
  result : Result a start.mem stop.mem
  steps : run P k start = PMF.pure stop
  pc : stop.pc = start.pc + 79
  live : stop.halted = false
  count : k ≤ a.ticks
  polynomial : k ≤ budget a.n a.m a.j
  charge : stop.time ≤ start.time + timeBound a hi start.pc
  bounds : LinkedBounds.PrefixBounds P start k hi (operandWidth a hi start.pc)
  frame : SameOutside (writes a) start.mem stop.mem
  confined : PrefixIn text start.mem k (writes a)
  trace : WritePrefix P start k (writes a)

/-- No condition on caller code before entry or after return. -/
theorem keyRow_placed (l : Layout a w) {P : Program} {start : State}
    (h : Stored a start.mem) (live : start.halted = false)
    (atEntry : At P start.pc (fragment ctl (lowered text) start.pc)) :
    ∃ stop k, Execution a w.hi P start stop k := by
  let tight : Window := {w with width := a.width}
  have fit : Layout a tight :=
    ⟨l.srcLow, l.matLow, l.dstLow, l.srcEnd, l.matEnd, l.dstEnd, l.srcSep, l.matSep, le_rfl⟩
  obtain ⟨v,k,path,limit,value,frame,writesAll⟩ := run_ticks fit h
  obtain ⟨stop,mem,pc,alive,span⟩ := path start rfl
  have cert := span P live atEntry (start.pc+79) (by rw [text_size])
  have cost := limit.trans (ticks_le a)
  refine ⟨stop, k, mem.symm ▸ value, cert.run, ?_, alive live, limit, cost,
    ?_, cert.prefix, mem.symm ▸ frame, writesAll, writesAll P start rfl live atEntry⟩
  · rw [pc, text_size]
  · exact cert.time.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left (tight.unit (start.pc+79)) cost) _)

/-- Inputs and caller registers are preserved at every intermediate clock. -/
theorem Execution.during {P : Program} {start stop : State} {k : ℕ}
    (e : Execution a w.hi P start stop k) (l : Layout a w) (h : Stored a start.mem)
    {t : ℕ} (ht : t ≤ k) {v : State} (hv : v ∈ (run P t start).support) :
    SameOutside (writes a) start.mem v.mem ∧ Stored a v.mem ∧
      ∀ p, 210 ≤ p → p ≤ 255 → v.mem p = start.mem p := by
  have f := e.trace.frame t ht v hv
  exact ⟨f, h.frame l f, fun p hp hq => f p (l.reg p hp hq)⟩

end CVPRelease.KeyRow
