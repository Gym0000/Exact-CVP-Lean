import ExactCVP.ReleaseWalkAdvanceCost

/-!
# Physical execution and continuation

The observations below all belong to one returning execution in the
caller's program. Its clock is the sum of instruction costs in the block
semantics. The instruction bound is also its exact length.
-/

namespace CVPRelease.WalkAdvance

open WalkState CVP.Checks.AVW.HighBits
open LinftySVP.Algorithm (Memory Program run run_add WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose Guest

/-- The live state at the first instruction beyond the block. -/
structure Return (H : Program) (h P : ℕ) (z y : Machine) (t : State) : Prop where
  move : Adaptive.Move H writes (budget h P) z y ⟨ticks, bill z.mem⟩
  next : y.pc = z.pc + (lowered text).size
  memory : y.mem = evalBlock ops z.mem
  cursor : t.At h P y.mem
  power : y.mem 34 = blocks P
  same : SameOutside writes z.mem y.mem
  written : PrefixIn text z.mem ticks writes
  bounds : PrefixBounds H z ticks 258 (width h P + 11)

variable {h P : ℕ} {s t : State} {b : Bool} {H : Program} {z y : Machine}

/-- Neither well-formedness nor a bound on the entry PC is needed to
execute the fragment at an arbitrary live placement. -/
theorem placed (hp : 2 ≤ P) (side : z.mem 211 = P) (a : s.At h P z.mem)
    (v : s.Valid h) (ask : s.phase = .ask) (bit : z.mem 229 = Verdict.word b)
    (live : z.halted = false) (pl : Placed H z.pc code) :
    ∃ y, Return H h P z y (s.step b) := by
  have loc : At H z.pc (fragment ctl (lowered text) z.pc) := by
    rw [fragment_eq]
    exact pl
  have cert := checked hp side a v ask bit
  obtain ⟨y, mem, pc, alive, span⟩ := Steps.block ops cert.safe z rfl
  have actual := (span H live loc _ le_rfl).run
  have clock := Clear.block_time cert.safe live loc actual
  have pre := prefixIn_block ops cert.safe cert.targets
  have bounds := block_prefix cert.safe live loc
  rw [length_ops, window_hi, operand_width] at bounds
  have result : Result (s.step b) h P y.mem := mem.symm ▸ cert.result
  refine ⟨y, ⟨⟨?_, alive live, clock, ?_⟩, le_rfl, bill_le cert.safe⟩, pc, mem, result.1,
    result.2, ?_, ?_, bounds⟩
  · rwa [length_ops] at actual
  · rw [length_ops] at pre
    exact pre H z rfl live loc
  · rw [mem]
    exact evalBlock_frame cert.targets
  · rwa [length_ops] at pre

/-- A leave connector with the memory-only successor of the vote. -/
theorem move (hp : 2 ≤ P) (side : z.mem 211 = P) (a : s.At h P z.mem)
    (v : s.Valid h) (ask : s.phase = .ask) (bit : z.mem 229 = Verdict.word b)
    (live : z.halted = false) (pl : Placed H z.pc code) :
    ∃ y, Adaptive.Move H writes (budget h P) z y ⟨ticks, bill z.mem⟩ ∧
      y.pc = z.pc + (lowered text).size ∧ (dispatch z.mem).At h P y.mem ∧
      SameOutside writes z.mem y.mem ∧ PrefixIn text z.mem ticks writes := by
  obtain ⟨y, out⟩ := placed hp side a v ask bit live pl
  rw [a.dispatch bit]
  exact ⟨y, out.move, out.next, out.cursor, out.same, out.written⟩

namespace Return

theorem resume (out : Return H h P z y t) (n : ℕ) :
    run H (ticks + n) z = run H n y := by
  rw [run_add, out.move.path.run_eq, PMF.pure_bind]

theorem frame_at (out : Return H h P z y t) {k : ℕ} (hk : k ≤ ticks)
    {u : Machine} (hu : u ∈ (run H k z).support) : SameOutside writes z.mem u.mem :=
  out.move.path.writes.frame k hk u hu

/-- The caller's high bank, even the compiler's control cell, is
preserved at every supported prefix. -/
theorem protected_at (out : Return H h P z y t) {k : ℕ} (hk : k ≤ ticks)
    {u : Machine} (hu : u ∈ (run H k z).support) :
    u.mem 204 = z.mem 204 ∧ (∀ i, 210 ≤ i → i ≤ 229 → u.mem i = z.mem i) ∧
    u.mem 240 = z.mem 240 ∧ ∀ i ≥ 256, u.mem i = z.mem i := by
  have fr := out.frame_at hk hu
  exact ⟨fr _ (by rw [mem_writes]; omega), fun i _ _ => fr i (by rw [mem_writes]; omega),
    fr _ (by rw [mem_writes]; omega), fun i _ => fr i (by rw [mem_writes]; omega)⟩

theorem peak (out : Return H h P z y t) (wf : WellFormed z) :
    WellFormed y ∧ y.peak ≤ z.peak + 2 * (budget h P).time := by
  have member : y ∈ (run H ticks z).support := by
    rw [out.move.path.run_eq, PMF.mem_support_pure_iff]
  have le := LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed H ticks z y wf member
  rw [out.move.path.time, Nat.add_sub_cancel_left] at le
  exact ⟨out.move.well wf, le.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ out.move.bound.2) _)⟩

end Return

/-- A concrete link with an arbitrary prefix and suffix. The suffix
can be empty or can destroy the answer on its very first instruction. -/
theorem embedded (before after : Program) (pc : z.pc = before.length)
    (hp : 2 ≤ P) (side : z.mem 211 = P) (a : s.At h P z.mem)
    (v : s.Valid h) (ask : s.phase = .ask) (bit : z.mem 229 = Verdict.word b)
    (live : z.halted = false) :
    let H := before ++ code ++ after
    ∃ y, Return H h P z y (s.step b) ∧ H[y.pc]? = after[0]? ∧
      ∀ n, run H (ticks+n) z = run H n y := by
  intro H
  have pl : Placed H z.pc code := pc.symm ▸ placed_code before after
  obtain ⟨y, out⟩ := placed hp side a v ask bit live pl
  refine ⟨y, out, ?_, out.resume⟩
  rw [out.next, pc, text_size, ← code_length, ← List.length_append]
  unfold H
  rw [List.getElem?_append_right le_rfl, Nat.sub_self]

#print axioms placed
#print axioms move
#print axioms Return.frame_at
#print axioms Return.protected_at
#print axioms Return.peak
#print axioms embedded

end CVPRelease.WalkAdvance
