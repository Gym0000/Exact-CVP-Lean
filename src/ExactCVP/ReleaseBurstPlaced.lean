import ExactCVP.ReleaseBurstAccess

/-! Placement in arbitrary caller code. The live return, actual time
charge, operand bounds, source protection and load schedule all use the
same initial state, program, clock count and run. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Burst

variable {w : Window} {u p m B q k n : ℕ} {right : Bool} {i j : Fin u}
variable {a v : Memory} {row : Array (Fin u)} {xs : List (Fin u)}

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {L : ℕ} {P : Program} {s z : State}

/-- The common prefix frame at all clocks, including the final return. -/
def Throughout (P : Program) (s : State) (t : ℕ) (inv : Memory → Prop) : Prop :=
  ∀ l ≤ t, ∀ v ∈ (run P l s).support, inv v.mem

structure Placed (w : Window) (L : ℕ) (P : Program) (s : State)
    (p : ℕ) (row : Array (Fin u)) (i : Fin u) (right : Bool) (B q : ℕ) (z : State) : Prop
    extends Groups.Returned w L P s burst (ticks (min B row.size))
      (footprint q (min B row.size)) (Result p row i right B q) z (ticks (min B row.size)) where
  trace : Recorded P s (schedule p q (min B row.size))
  sources : Throughout P s (ticks (min B row.size))
    (fun mem => Fixed p row.size i right mem ∧ RowAt mem p row)
  reads : ReadBound P s (ticks (min B row.size)) p (min B row.size)

/-- There is no alignment, initial clock, random tape or workspace premise. -/
theorem burst_placed (lay : Layout w p row.size q B) (input : Input p row i right B q s.mem)
    (wide : Fits w i (row.toList.take B)) (live : s.halted = false)
    (atPC : At P s.pc (fragment ctl (lowered burst) s.pc))
    (limit : s.pc + (lowered burst).size ≤ L) :
    ∃ z, Placed w L P s p row i right B q z := by
  obtain ⟨z,ret⟩ := (burst_exact lay input wide).placed live atPC limit
  have trace := burst_trace lay input wide P s rfl live atPC
  refine ⟨z,ret,trace,?_,trace.readBound⟩
  intro l hl v hv
  exact input.keep lay (min_le_left _ _) ((ret.writes.frame l hl v hv).mono footprint_sub)

theorem Placed.frame_at (path : Placed w L P s p row i right B q z) :
    Throughout P s (ticks (min B row.size))
      (SameOutside (footprint q (min B row.size)) s.mem) :=
  path.writes.frame

/-- All high inputs disjoint from the emitted cells are preserved at every
clock. This applies also to unused output capacity and the previous output. -/
theorem Placed.protect (path : Placed w L P s p row i right B q z)
    {x : ℕ} {ys : List ℤ} (high : 256 < x)
    (sep : Disjoint (rg x ys.length) (rg q (3*min B row.size))) (data : WordsAt s.mem x ys) :
    Throughout P s (ticks (min B row.size)) (fun mem => WordsAt mem x ys) :=
  fun l hl v hv => keep_words high sep data ((path.frame_at l hl v hv).mono footprint_sub)

theorem Placed.registers (path : Placed w L P s p row i right B q z) (high : 256 < q) :
    Throughout P s (ticks (min B row.size))
      (fun mem => ∀ x, x ≤ 255 → (x < 20 ∨ 25 < x) → x ≠ 204 → x ≠ 205 → mem x = s.mem x) := by
  intro l hl v hv x lo outside d e
  exact path.frame_at l hl v hv x (fun h => by
    have hit := footprint_sub h
    rw [mem_writes, mem_regs] at hit
    omega)

/-- The exact original word at each physical load on the charged run. -/
theorem Placed.partner (path : Placed w L P s p row i right B q z) (hk : k < min B row.size) :
    ∃ v d r, run P (20*k+7) s = PMF.pure v ∧ v.halted = false ∧
      P[v.pc]? = some (.load d r) ∧ (v.mem r).toNat = p+k ∧
      v.mem (v.mem r).toNat = ((row[k]'(by omega)).val : ℤ) := by
  obtain ⟨v,d,r,step,live,fetch,addr⟩ := path.trace.load hk
  refine ⟨v,d,r,step,live,fetch,addr,?_⟩
  have hv : v ∈ (run P (20*k+7) s).support := by rw [step]; simp
  have saved := (path.sources _ (by unfold ticks; omega) _ hv).2
  rw [addr]
  exact saved.get _

theorem Placed.suppressed (path : Placed w L P s p row i right B q z)
    (high : 256 < p) (cut : B ≤ k) :
    AtSteps P (ticks (min B row.size)) s (fun mem op => p+k ∉ readCells mem op) :=
  path.reads.no_suppressed high cut

theorem Placed.no_payload (path : Placed w L P s p row i right B q z)
    (empty : B = 0 ∨ row.size = 0) :
    AtSteps P 8 s (fun mem op => ∀ x ∈ readCells mem op, x ≤ 256) := by
  have read := path.reads
  rw [show min B row.size = 0 by omega] at read
  exact read.empty

/-- The schedule and exclusion of high reads do not require a placement
limit. Only charging the code needs a bound on the jump targets. -/
theorem burst_access (lay : Layout w p row.size q B) (input : Input p row i right B q s.mem)
    (wide : Fits w i (row.toList.take B)) (live : s.halted = false)
    (atPC : At P s.pc (fragment ctl (lowered burst) s.pc)) :
    Slots.Observed P s (schedule p q (min B row.size)) ∧
    ReadBound P s (ticks (min B row.size)) p (min B row.size) ∧
    ∀ l < min B row.size, LoadsAt P s (20*l+7) (p+l) := by
  have trace := burst_trace lay input wide P s rfl live atPC
  exact ⟨trace.observed,trace.readBound,fun _ hl => trace.load hl⟩


theorem address_read_or_written (a : Memory) (op : Instr) (x : ℕ)
    (hit : x ∈ memoryAddresses a op) : x ∈ readCells a op ∨ writeTarget a op = some x := by
  cases op <;> simp [memoryAddresses, readCells, writeTarget] at * <;> grind

/-- A bound for every physical RAM address, including direct operands and
destinations as well as the effective addresses of loads and stores. -/
theorem Placed.touches (path : Placed w L P s p row i right B q z) :
    AtSteps P (ticks (min B row.size)) s (fun mem op => ∀ x ∈ memoryAddresses mem op,
      LocalReg x ∨ (p ≤ x ∧ x < p+min B row.size) ∨ (q ≤ x ∧ x < q+3*min B row.size)) := by
  intro l hl v hv live op fetch x hit
  rcases address_read_or_written _ _ _ hit with read | write
  · exact (path.trace.sources l hl v hv live op fetch x read).imp_right Or.inl
  · have mem := footprint_sub (path.writes l hl v hv live op fetch x write)
    rw [mem_writes, mem_regs] at mem
    unfold LocalReg
    omega

theorem Placed.untouched (path : Placed w L P s p row i right B q z) (layout : Layout w p row.size q B) :
    AtSteps P (ticks (min B row.size)) s (fun mem op => ∀ x ∈ memoryAddresses mem op,
      x < 206 ∨ 255 < x) := by
  intro l hl v hv live op fetch x hx
  have hit := path.touches l hl v hv live op fetch x hx
  have := layout.src
  have := layout.dst
  unfold LocalReg at hit
  omega

/-- No unused cell is read or written, even transiently. -/
theorem Placed.unused (path : Placed w L P s p row i right B q z) (layout : Layout w p row.size q B)
    {x : ℕ} (start : q+3*min B row.size ≤ x) (stop : x < q+3*B) :
    AtSteps P (ticks (min B row.size)) s (fun mem op => x ∉ memoryAddresses mem op) := by
  intro l hl v hv live op fetch hit
  have high := layout.dst
  rcases path.touches l hl v hv live op fetch x hit with reg | src | dst
  · unfold LocalReg at reg
    omega
  · exact Finset.disjoint_left.mp layout.separate (mem_rg.mpr ⟨src.1, by omega⟩)
      (mem_rg.mpr ⟨by omega, stop⟩)
  · omega

end CVPRelease.Burst
