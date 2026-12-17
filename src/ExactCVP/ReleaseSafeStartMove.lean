import ExactCVP.ReleaseSafeStartCursor

/-!
# Complete charged relocation at any PC

The induction stops after each bottom test. Thus the observable breakpoints
include the initial cursors and every partial table, as well as the live exit.
-/

namespace CVPRelease.SafeStart

open LinftySVP.Algorithm (Program State Memory Instr bits addressBits run loadBits init execute
  WellFormed space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib (WordsAt PrefixIn rg)
open RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule)
open Spec (Basis cvpBits)

variable {w : Window} {P : Program} {s z : State} {L N b i k : ℕ} {zs : List ℤ}

def moveTicks (i : ℕ) := 5 + 6*i

theorem round_placed (fit : Fits w L zs) (cur : Cursor L zs i s.mem)
    (next : i < zs.length) (live : s.halted = false)
    (place : At P s.pc (loopCode s.pc)) (costPC : s.pc + 6 ≤ b) :
    ∃ z, Segment w L zs.length b P s z 6 ∧ Cursor L zs (i+1) z.mem ∧
      z.pc = if i+1 < zs.length then s.pc else s.pc+6 := by
  obtain ⟨trace, cursor⟩ := copy_trace fit cur next
  obtain ⟨y, path, pc, mem⟩ := trace.placed live place.left
    (show s.pc + 5 ≤ b by omega)
  change y.pc = s.pc + 5 at pc
  rw [← mem] at cursor
  have fetch : P[y.pc]? = some (.jmpPos 11 s.pc) := by
    rw [pc]
    exact place.right 0 Nat.zero_lt_one
  have last : Segment w L zs.length b P y (testState 11 s.pc y) 1 :=
    Segment.test path.live fetch (by omega) (by have := fit.high; omega) (cursor.guard fit)
  refine ⟨_, path.join last, cursor, ?_⟩
  rw [LinftySVP.Algorithm.Structured.testState_pc, pc, cursor.left]
  split_ifs <;> omega

/-- After i iterations the first i signed integers agree with the original
table. The count, both pointers and the PC are measured in the same run. -/
theorem move_prefix (fit : Fits w L zs) (ct : Counters L s.mem)
    (src : WordsAt s.mem 30 zs) (count : s.mem 11 = ↑zs.length) (nonempty : 0 < zs.length)
    (live : s.halted = false) (place : At P s.pc (moveCode s.pc)) (costPC : s.pc+11 ≤ b)
    (bound : i ≤ zs.length) :
    ∃ z, Segment w L zs.length b P s z (moveTicks i) ∧ Cursor L zs i z.mem ∧
      z.pc = if i < zs.length then s.pc+5 else s.pc+11 := by
  induction i with
  | zero =>
    obtain ⟨trace, cursor⟩ := start_trace fit ct src count
    obtain ⟨z, path, pc, mem⟩ := trace.placed live place.left (show s.pc+5 ≤ b by omega)
    rw [ite_eq_left nonempty]
    exact ⟨z, path, mem.symm ▸ cursor, pc⟩
  | succ i ih =>
    obtain ⟨x, first, cur, pc⟩ := ih (by omega)
    rw [ite_eq_left (show i < zs.length from bound)] at pc
    have here : At P x.pc (loopCode x.pc) := by rw [pc]; exact place.right
    obtain ⟨z, last, finished, out⟩ :=
      round_placed fit cur bound first.live here (b := b) (by omega)
    rw [show moveTicks (i+1) = moveTicks i + 6 by unfold moveTicks; omega]
    rw [pc] at out
    exact ⟨z, first.join last, finished, out⟩

/-- Exact fuel and complete table relocation with no condition on old scratch
or destination contents. The window is used only to price executed operands. -/
theorem move_placed (fit : Fits w L zs) (ct : Counters L s.mem)
    (src : WordsAt s.mem 30 zs) (count : s.mem 11 = ↑zs.length) (nonempty : 0 < zs.length)
    (live : s.halted = false) (place : At P s.pc (moveCode s.pc)) (costPC : s.pc+11 ≤ b) :
    ∃ z, Segment w L zs.length b P s z (moveTicks zs.length) ∧
      Cursor L zs zs.length z.mem ∧ WordsAt z.mem (a L) zs ∧ z.pc = s.pc+11 := by
  obtain ⟨z, path, cur, pc⟩ :=
    move_prefix fit ct src count nonempty live place costPC (i := zs.length) le_rfl
  exact ⟨z, path, cur, cur.table, by simpa using pc⟩

/-- At every observation time during the copy, including between a load and
its store, all cells from 30 to the new base still have their entry values. -/
theorem Segment.protected (h : Segment w L N b P s z k) {j : ℕ} (early : j ≤ k)
    {u : State} (hu : u ∈ (run P j s).support) (p : ℕ) (lo : 30 ≤ p) (hi : p < a L) :
    u.mem p = s.mem p :=
  h.writes.frame j early u hu p (by rw [mem_moveWrites]; omega)

theorem Segment.source (h : Segment w L zs.length b P s z k) (fit : Fits w L zs)
    (src : WordsAt s.mem 30 zs) {j : ℕ} (early : j ≤ k)
    {u : State} (hu : u ∈ (run P j s).support) : WordsAt u.mem 30 zs :=
  fit.keep (h.writes.frame j early u hu) src

/-- The protected tape and its length survive the entire move, even if some
of their cells will be reused once the structured bank becomes active. -/
theorem Segment.tape {xs : List Bool} (h : Segment w xs.length N b P s z k)
    (saved : CVPBase.RAM.Relocate.Saved xs s.mem) {j : ℕ} (early : j ≤ k)
    {u : State} (hu : u ∈ (run P j s).support) :
    CVPBase.RAM.Relocate.Saved xs u.mem := by
  have sep := (CVPBase.RAM.Relocate.separation xs.length).1
  have gap := (beyond xs.length).2
  unfold CVPBase.RAM.Relocate.limit at gap
  exact ⟨(h.protected early hu _ sep (by omega)).trans saved.header,
    fun i => (h.protected early hu _ (by omega) (by omega)).trans (saved.tag i)⟩

theorem Segment.addresses (h : Segment w L N b P s z k) {j : ℕ} (early : j < k)
    {u : State} (hu : u ∈ (run P j s).support) (live : u.halted = false)
    {op : Instr} (fetch : P[u.pc]? = some op) :
    lowDirect op = true ∧ (∀ d r, op = .load d r →
      30 ≤ u.mem r ∧ u.mem r < ↑(30 + N : ℕ)) ∧
    (∀ r x, op = .store r x → ↑(a L) ≤ u.mem r ∧ u.mem r < ↑(F₀ L N)) := by
  have ok := h.access j early u hu live op fetch
  refine ⟨ok.1, ?_, ?_⟩
  · rintro d r rfl
    exact ok.2
  · rintro r x rfl
    exact ok.2

end CVPRelease.SafeStart

#print axioms CVPRelease.SafeStart.moveTicks
#print axioms CVPRelease.SafeStart.move_prefix
#print axioms CVPRelease.SafeStart.move_placed
#print axioms CVPRelease.SafeStart.Segment.protected
#print axioms CVPRelease.SafeStart.Segment.tape
#print axioms CVPRelease.SafeStart.Segment.addresses
