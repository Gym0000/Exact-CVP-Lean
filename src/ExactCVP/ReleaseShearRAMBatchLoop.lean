import ExactCVP.ReleaseShearRAMBatch

/-! # Counted batch loop and preservation of previously published rows -/

namespace CVPRelease.ShearRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {n k w : ℕ} {W : Window} {p : Pointers} {C : LevelReuse.Cache n}
  {T : ZM n n} {hk : k ≤ n} {m u : Memory}

def Published (p : Pointers) (C : LevelReuse.Cache n) (T : ZM n n)
    (hk : k ≤ n) (a : ℕ) (m : Memory) : Prop :=
  ∀ i : Fin k, a ≤ i.val → WordsAt m (loc p n i).dst (atRow C T hk i).words

structure BatchInv (p : Pointers) (C : LevelReuse.Cache n) (T : ZM n n)
    (hk : k ≤ n) (a : ℕ) (m : Memory) : Prop where
  data : BatchInput p C T hk m
  count : m 80 = (a : ℤ)
  ptr : m 81 = (frontier p n (k-a) : ℤ)
  one : m 82 = 1
  zero : m 83 = 0
  done : Published p C T hk a m

theorem Published.keep {a : ℕ} (d : Published p C T hk a m) (high : 257 < p.dst)
    (fr : SameOutside (bankSet 84) m u) : Published p C T hk a u := by
  intro i le
  apply wordsAt_frame (d i le) fr
  apply Finset.disjoint_left.mpr
  intro z hz h
  rw [mem_bankSet] at hz
  rw [mem_rg] at h
  have := loc_lo p n i
  omega

theorem Published.extend (i : Fin k) (d : Published p C T hk (i.val+1) m)
    (high : 257 < p.dst)
    (fr : SameOutside (footprint 70 (loc p n i).dst (rowLen n)) m u)
    (new : WordsAt u (loc p n i).dst (atRow C T hk i).words) :
    Published p C T hk i.val u := by
  intro j le
  rcases le.eq_or_lt with eq | lt
  · rw [← Fin.ext eq]
    exact new
  apply wordsAt_frame (d j lt) fr
  apply Finset.disjoint_left.mpr
  intro z hz h
  rw [mem_footprint] at hz
  rw [mem_rg, Row.length] at h
  have := loc_lo p n j
  have := loc_before p n lt
  omega

theorem BatchInv.transfer {a : ℕ} (d : BatchInv p C T hk a m) (b : BatchLayout W p n k) :
    BatchInv p C T hk a (m.update ctl 1) := by
  have fr := SameOutside.update_singleton m ctl 1
  have g := fr.mono (Finset.singleton_subset_iff.mpr (control 84))
  exact ⟨d.data.frame b (g.mono (bank_sub le_rfl)), (fr 80 (by decide)).trans d.count,
    (fr 81 (by decide)).trans d.ptr,(fr 82 (by decide)).trans d.one,
    (fr 83 (by decide)).trans d.zero,d.done.keep b.dst g⟩

theorem batch_init (b : BatchLayout W p n k) (h : BatchInput p C T hk m) :
    Runs W (block batchInit) m 4 (bankSet 84) (BatchInv p C T hk k) := by
  have wr : writesIn (bankSet 84) batchInit m := by
    simp [batchInit, writesIn, writeAddress, Named.Op.lower]
  refine Runs.block batchInit ?_ wr ⟨h.frame b ((evalBlock_frame wr).mono (bank_sub le_rfl)),
    ?_,?_,?_,?_,fun i hi => by omega⟩
  · have room := b.room
    have top := b.top
    have lim := b.targets.top
    have wp := address_word (w := W) (show p.dst ≤ W.hi by omega)
    have wk := address_word (w := W) (show k ≤ W.hi by omega)
    have one : 1 ≤ (W.env 0).width := by simp [Window.env]
    simp at wp wk
    simp [batchInit, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, h.cut, h.dest]
    omega
  all_goals simp [batchInit, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    h.cut, h.dest, frontier]

structure Selected (p : Pointers) (C : LevelReuse.Cache n) (T : ZM n n)
    (hk : k ≤ n) (i : Fin k) (m : Memory) : Prop where
  active : Active (loc p n i) (atRow C T hk i) m
  data : BatchInput p C T hk m
  count : m 80 = (i.val : ℤ)
  one : m 82 = 1
  zero : m 83 = 0
  done : Published p C T hk (i.val+1) m

theorem select_run (b : BatchLayout W p n k) (i : Fin k)
    (h : BatchInv p C T hk (i.val+1) m) :
    Runs W (block selectOps) m 6 (bankSet 84) (Selected p C T hk i) := by
  have wr : writesIn (bankSet 84) selectOps m := by
    simp [selectOps, writesIn, writeAddress, Named.Op.lower]
  have fr := evalBlock_frame wr
  have d := h.data.frame b (fr.mono (bank_sub le_rfl))
  have ptr : m 81 = ((loc p n i).dst : ℤ) := by
    rw [h.ptr, loc, reverse_index]
  refine Runs.block selectOps ?_ wr
    ⟨⟨d.data i,?_,?_,?_,?_⟩,d,?_,?_,?_,h.done.keep b.dst fr⟩
  · have room := b.room
    have row := b.lines.top
    have src := b.targets.top
    have dest := (b.row i).top
    have lim := line_hi n i
    have wn := address_word (b.row i).len
    have wi := address_word (w := W) (show i.val ≤ W.hi by omega)
    have wk := address_word (w := W) (show i.val+1 ≤ W.hi by omega)
    have wl := address_word (w := W) (show p.line ≤ W.hi by omega)
    have wt := address_word (w := W) (show p.target ≤ W.hi by omega)
    have wo := address_word (w := W) (show (loc p n i).dst ≤ W.hi by omega)
    have ws := address_word (w := W) (show i.val*n ≤ W.hi by omega)
    have one : 1 ≤ (W.env 0).width := by simp [Window.env]
    simp at wn wi wk wl wt wo ws
    simp [selectOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, h.count, h.one, h.zero, h.data.linePtr,
      h.data.targetPtr, h.data.count, ptr]
    omega
  all_goals simp [selectOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    h.count, h.one, h.zero, h.data.linePtr, h.data.targetPtr, h.data.count, ptr, loc,
    atRow, fromCache]

theorem bump_run {i : Fin k} (b : BatchLayout W p n k) (d : BatchInput p C T hk m)
    (count : m 80 = (i.val : ℤ)) (one : m 82 = 1) (zero : m 83 = 0)
    (ptr : m 61 = (frontier p n (k-i.val) : ℤ)) (done : Published p C T hk i.val m) :
    Runs W (block bumpOps) m 1 (bankSet 84) (BatchInv p C T hk i.val) := by
  have wr : writesIn (bankSet 84) bumpOps m := by
    simp [bumpOps, writesIn, writeAddress, Named.Op.lower]
  have fr := evalBlock_frame wr
  refine Runs.block bumpOps ?_ wr ⟨d.frame b (fr.mono (bank_sub le_rfl)),?_,?_,?_,?_,
    done.keep b.dst fr⟩
  · have room := b.room
    have top : frontier p n k ≤ W.hi := b.top
    have wp := address_word ((frontier_mono (Nat.sub_le k i.val)).trans top)
    simp at wp
    simp [bumpOps, safeBlock, safeOp, Named.Op.lower, instruction, memoryAddresses,
      operands, ptr, zero]
    omega
  all_goals simp [bumpOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, count,
    one, zero, ptr]

theorem batch_round (b : BatchLayout W p n k) (wide : width n w ≤ W.width)
    (i : Fin k) (fits : Fits (atRow C T hk i) w) (h : BatchInv p C T hk (i.val+1) m) :
    Runs W batchBody m (6 + (coreTicks n w + 1)) (batchWrites p.dst n k)
      (BatchInv p C T hk i.val) := by
  refine thenRun (select_run b i h) (bank_sub le_rfl) ?_
  intro u _ sel
  refine thenRun (core_final ⟨b.row i,fits,wide⟩ sel.active) (row_sub p n i) ?_
  intro v f out
  have hi := (b.row i).dst
  have cnt := (f 80 (by rw [mem_footprint]; omega)).trans sel.count
  have one := (f 82 (by rw [mem_footprint]; omega)).trans sel.one
  have zero := (f 83 (by rw [mem_footprint]; omega)).trans sel.zero
  have data := sel.data.frame b (f.mono (row_sub p n i))
  have done := Published.extend i sel.done b.dst f out.1
  have ptr := out.2
  rw [loc_next] at ptr
  exact (bump_run b data cnt one zero ptr done).mono (bank_sub le_rfl) le_rfl (fun _ _ a => a)

/-- Each successful test executes an entire row from the next smaller
coordinate. The failed final test is charged even for k = 0. -/
theorem batch_runs (b : BatchLayout W p n k) (wide : width n w ≤ W.width)
    (fits : ∀ i, Fits (atRow C T hk i) w) (d : BatchInput p C T hk m) :
    Runs W batchText m (batchTicks n w k) (batchWrites p.dst n k)
      (fun u => WordsAt u p.dst (tableWords C T hk)) := by
  unfold batchText batchTicks
  refine thenRun (batch_init b d) (bank_sub le_rfl) ?_
  intro u _ h
  have top := b.targets.top
  have loop := Runs.countdown (r := r[80]) (body := batchBody) (ticks := 6+(coreTicks n w+1))
    (I := BatchInv p C T hk) (E := batchWrites p.dst n k) b.room (bank_sub le_rfl (control 84))
    (by omega) h (fun _ _ v => v.count) (fun _ _ v => v.transfer b)
    (fun i _ hi v => batch_round b wide ⟨i,hi⟩ (fits _) v)
  exact loop.result fun _ _ v => table_iff.mpr (fun i => v.done i (Nat.zero_le _))

#print axioms select_run
#print axioms batch_round
#print axioms batch_runs
end CVPRelease.ShearRAM
