import ExactCVP.ReleaseRouteBatchCode

/-! # Exact execution of the descriptor arithmetic and group loop -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteBatch
open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.PairStream
open Edge (ExactRun)

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {a : Batch} {m v : Mem}

theorem Batch.bounds (a : Batch) :
    a.j+1 ≤ a.window.hi ∧ a.l+1 ≤ a.window.hi ∧ a.stride ≤ a.window.hi ∧
    a.u ≤ a.window.hi ∧ a.p ≤ a.window.hi ∧ a.paths ≤ a.window.hi := by
  have j : a.j+1 ≤ a.stride := RouteTape.record_depth 0 a.l a.j
  have l : a.l+1 ≤ a.stride := by
    rw [a.stride_eq]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  rw [a.top]
  unfold free marks paths
  omega

structure Shape (a : Batch) (m : Mem) : Prop where
  width : m 202 = (a.l : ℤ)
  depth : m 203 = (a.j : ℤ)
  count : m 204 = (a.u : ℤ)

structure Ready (a : Batch) (m : Mem) : Prop extends Shape a m where
  groups : m 114 = (a.N : ℤ)
  args : TapeRAM.Args m a.p a.len

theorem shape_exact (h : Valid a) (e : Input a m) :
    ∃ v, ExactRun a.window (block shapeOps) m v 6 setupRegs ∧
      Shape a v ∧ v 23 = ((a.j+1 : ℕ) : ℤ) ∧ v 20 = (a.l : ℤ) ∧ v 113 = (a.p : ℤ) := by
  have hi := h.room
  obtain ⟨hj,hl,_,hu,_⟩ := a.bounds
  have one : mag (1 : ℤ) ≤ (a.window.env 0).width := address_word (i := 1) (by omega)
  have wj : addrBits a.j ≤ (a.window.env 0).width := address_word (by omega)
  have wu := RouteKeysRAM.addressWidth hu
  have ws : mag ((a.j : ℤ)+1) ≤ (a.window.env 0).width := by
    rw [← Int.natCast_succ]; exact address_word hj
  have twice : mag ((a.j : ℤ)+1+(a.j+1)) ≤ (a.window.env 0).width := by
    have bound := address_word (w := a.window) (i := a.l) (Nat.le_of_succ_le hl)
    simpa only [Batch.l, Front.groupBits, two_mul, Nat.cast_add, Nat.cast_one] using bound
  have ok : safeBlock a.window shapeOps m := by
    simp [shapeOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      operands, memoryAddresses, Finsupp.update_apply, e.level, e.rows, one, wj, wu, ws, twice]
    omega
  have wr : writesIn setupRegs shapeOps m := by
    simp [shapeOps, writesIn, Named.Op.lower, writeAddress, setupRegs]
  refine ⟨_, ExactRun.ofBlock shapeOps ok wr, ⟨?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp [shapeOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, e.level,
    e.rows, e.free, Batch.l, Front.groupBits, two_mul]

theorem length_exact (h : Valid a) (s : Shape a m) (d : m 23 = ((a.j+1 : ℕ) : ℤ))
    (p : m 113 = (a.p : ℤ)) (power : m 21 = (a.N : ℤ)) :
    ∃ v, ExactRun a.window (block lengthOps) m v 6 setupRegs ∧ Ready a v := by
  have hi := h.room
  obtain ⟨hj,hl,stride,hu,hp,_⟩ := a.bounds
  have one : mag (1 : ℤ) ≤ (a.window.env 0).width := address_word (i := 1) (by omega)
  have wp := RouteKeysRAM.addressWidth hp
  have wu := RouteKeysRAM.addressWidth hu
  have wl := RouteKeysRAM.addressWidth (Nat.le_of_succ_le hl)
  have wd : mag ((a.j : ℤ)+1) ≤ (a.window.env 0).width := by
    rw [← Int.natCast_succ]; exact address_word hj
  have ws : mag ((a.l : ℤ)+1) ≤ (a.window.env 0).width := by
    rw [← Int.natCast_succ]; exact address_word hl
  have wN : addrBits a.N ≤ (a.window.env 0).width :=
    (PackRows.scale_width a.l).le.trans a.power_width
  have wrd : mag (((a.j : ℤ)+1)*(a.l+1)) ≤ (a.window.env 0).width := by
    rw [a.stride_eq] at stride
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul] using address_word stride
  have ok : safeBlock a.window lengthOps m := by
    simp [lengthOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, s.width, s.count, power, d, p,
      one, wp, wu, wl, wd, ws, wN, wrd]
    omega
  have wr : writesIn setupRegs lengthOps m := by
    simp [lengthOps, writesIn, Named.Op.lower, writeAddress, setupRegs]
  refine ⟨_, ExactRun.ofBlock lengthOps ok wr, ⟨⟨?_,?_,?_⟩,?_,⟨?_,?_⟩⟩⟩
  all_goals simp [lengthOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, power,
    d, p, s.width, s.depth, s.count, Batch.len, a.stride_eq]

/-- The real loop starts from one, doubles exactly l times and consumes
its counter. The length and group count are both physical results. -/
theorem setup_exact (h : Valid a) (e : Input a m) :
    ∃ v, ExactRun a.window setup m v (setupTicks a) setupRegs ∧ Ready a v := by
  obtain ⟨y, first, sh, d, exp, ptr⟩ := shape_exact h e
  obtain ⟨w, loop, power⟩ := PackRows.power_exact h.room a.power_width exp
  have keep := loop.frame
  have sw : Shape a w := ⟨(keep 202 (by decide)).trans sh.width,
    (keep 203 (by decide)).trans sh.depth, (keep 204 (by decide)).trans sh.count⟩
  obtain ⟨z, last, ready⟩ := length_exact h sw ((keep 23 (by decide)).trans d)
    ((keep 113 (by decide)).trans ptr) power
  exact ⟨z, first.seq ((loop.enlarge (by decide : Setup.loopWrites ⊆ setupRegs)).seq last), ready⟩

theorem setup_runs (h : Valid a) (e : Input a m) :
    Runs a.window setup m (setupTicks a) setupRegs (Ready a) := by
  obtain ⟨_, path, ready⟩ := setup_exact h e
  exact path.runs ready

/-- The tape writer does not consume the three saved descriptor words or N. -/
theorem Ready.keep (r : Ready a m) (h : Valid a)
    (fr : SameOutside (TapeRAM.tapeWrites a.p a.len) m v) : Ready a v := by
  have high := h.high
  have same (q : ℕ) (lo : 100 ≤ q) (hi : q ≤ 204) : v q = m q := by
    apply fr
    simp only [TapeRAM.tapeWrites, TapeRAM.descriptors, TapeRAM.writerRegs,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, mem_rg]
    omega
  exact ⟨⟨(same _ (by decide) (by decide)).trans r.width,
    (same _ (by decide) (by decide)).trans r.depth,
    (same _ (by decide) (by decide)).trans r.count⟩,
    (same _ (by decide) (by decide)).trans r.groups,
    ⟨(same _ (by decide) (by decide)).trans r.args.base,
     (same _ (by decide) (by decide)).trans r.args.len⟩⟩

#print axioms Batch.bounds
#print axioms shape_exact
#print axioms length_exact
#print axioms Ready.keep
#print axioms setupTicks
#print axioms setup_exact
#print axioms setup_runs

end CVPRelease.RouteBatch
