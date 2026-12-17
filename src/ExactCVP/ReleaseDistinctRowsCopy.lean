import ExactCVP.ReleaseDistinctRowsCode

/-! # One physical copy with a precise write footprint -/

namespace CVPRelease.DistinctRows

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured.Op renaming instruction → opInstruction, eval → evalOp, writeAddress → opWrite
open Edge (ExactRun)

variable {W : Window} {m v : Mem} {a b p t : ℕ} {x : Fin p → ℤ}

structure Cursor (m : Mem) (a b t : ℕ) : Prop where
  one : m 23 = 1
  fromPtr : m 24 = (a : ℤ)
  toPtr : m 25 = (b : ℤ)
  rem : m 26 = (t : ℤ)

/-- One word only. In particular, the destination's old value is unrestricted. -/
theorem move_exact {z : ℤ} (cur : Cursor m a b (t+1))
    (ha : 256 < a) (hb : 256 < b) (ea : a < W.hi) (eb : b < W.hi)
    (ht : t < W.hi) (read : m a = z) (wide : bitCount z ≤ (W.env 0).width) :
    ∃ v, ExactRun W (block moveOps) m v 5 (insert b rowRegs) ∧
      Cursor v (a+1) (b+1) t ∧ v b = z := by
  have one : bitCount (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wa : addrBits a ≤ (W.env 0).width := address_word ea.le
  have wb : addrBits b ≤ (W.env 0).width := address_word eb.le
  have wt : bitCount ((t : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word ht
  have nb (j : ℕ) (hj : j ≤ 256) : j ≠ b := by omega
  have nb' (j : ℕ) (hj : j ≤ 256) : b ≠ j := by omega
  have safe : safeBlock W moveOps m := by
    simp [moveOps, safeBlock, safeOp, Named.Op.lower, opInstruction, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, cur.one, cur.fromPtr, cur.toPtr, cur.rem, nb,
      read, one, wa, wb, wt, wide]
    omega
  have writes : writesIn (insert b rowRegs) moveOps m := by
    simp [moveOps, writesIn, Named.Op.lower, opWrite, evalOp,
      Finsupp.update_apply, cur.toPtr, mem_rowRegs]
  refine ⟨_, ExactRun.ofBlock moveOps safe writes, ⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp [moveOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, cur.one,
      cur.fromPtr, cur.toPtr, cur.rem, nb, nb', read]

/-- The next address and the verified prefix are indexed by the
number of coordinates left. -/
structure Copying (a b : ℕ) (x : Fin p → ℤ) (t : ℕ) (m : Mem) : Prop where
  cur : Cursor m (a+(p-t)) (b+(p-t)) t
  source : Edge.RowAt m a x
  copied : ∀ j : Fin p, j.val < p-t → m (b+j.val) = x j

theorem Copying.control (h : Copying a b x t m) (lay : Edge.RowLayout W a b p) :
    Copying a b x t (m.update ctl 1) := by
  have ha := lay.pHigh
  have hb := lay.qHigh
  have na (j : Fin p) : a+j.val ≠ ctl := by change a+j.val ≠ 256; omega
  have nb (j : Fin p) : b+j.val ≠ ctl := by change b+j.val ≠ 256; omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa [Finsupp.update_apply, show ctl = 256 from rfl] using h.cur.one
  · simpa [Finsupp.update_apply, show ctl = 256 from rfl] using h.cur.fromPtr
  · simpa [Finsupp.update_apply, show ctl = 256 from rfl] using h.cur.toPtr
  · simpa [Finsupp.update_apply, show ctl = 256 from rfl] using h.cur.rem
  · intro j
    simp [Finsupp.update_apply, na, h.source j]
  · intro j hj
    simp [Finsupp.update_apply, nb, h.copied j hj]

theorem Copying.step (h : Copying a b x (t+1) m) (lay : Edge.RowLayout W a b p)
    (free : Disjoint (rg a p) (rg b p)) (fit : Edge.Fits (W.env 0).width x) (ht : t < p) :
    ∃ v, ExactRun W (block moveOps) m v 5 (copyWrites b p) ∧ Copying a b x t v := by
  let i : Fin p := ⟨p-(t+1), by omega⟩
  obtain ⟨⟨ha, ea⟩, ⟨hb, eb⟩⟩ := lay.addresses i
  have high := lay.qHigh
  have low := lay.pHigh
  have bound := lay.pEnd
  obtain ⟨v, path, cur, val⟩ := move_exact h.cur ha hb ea eb (by omega) (h.source i) (fit i)
  have slot : b+i.val ∈ rg b p := mem_rg.mpr (by omega)
  have sub : insert (b+i.val) rowRegs ⊆ copyWrites b p :=
    Finset.insert_subset (Finset.mem_union_right _ slot) Finset.subset_union_left
  have next : p-t = i.val+1 := by dsimp [i]; omega
  refine ⟨v, path.enlarge sub, ⟨?_, ?_, ?_⟩⟩
  · rw [next, ← Nat.add_assoc, ← Nat.add_assoc]
    exact cur
  · intro j
    have miss := Finset.disjoint_right.mp free slot
    rw [mem_rg] at miss
    exact (path.frame _ (by rw [Finset.mem_insert, mem_rowRegs]; omega)).trans (h.source j)
  · intro j hj
    by_cases e : j.val = i.val
    · rw [Fin.ext e]
      exact val
    · have prev : j.val < p-(t+1) := by change j.val < i.val; omega
      exact (path.frame _ (by rw [Finset.mem_insert, mem_rowRegs]; omega)).trans (h.copied j prev)

/-- A row of length zero executes just the exit test. -/
theorem copyRow_exact (lay : Edge.RowLayout W a b p) (free : Disjoint (rg a p) (rg b p))
    (fit : Edge.Fits (W.env 0).width x) (cur : Cursor m a b p) (src : Edge.RowAt m a x) :
    ∃ v, ExactRun W copyRow m v (rowTicks p) (copyWrites b p) ∧ Edge.RowAt v b x := by
  have start : Copying a b x p m := ⟨by simpa using cur, src, fun _ hj => by omega⟩
  have bound := lay.qEnd
  have ctrl : ctl ∈ copyWrites b p := Finset.mem_union_left _ (by decide)
  obtain ⟨v, path, post, _⟩ := ExactRun.countdown (r := 26) (b := block moveOps)
    (I := Copying a b x) (ticks := 5) lay.room ctrl (by omega : p ≤ W.hi)
    (fun _ _ h => h.cur.rem) (fun _ _ h => h.control lay)
    (fun _ _ ht h => h.step lay free fit ht) start
  exact ⟨v, path, fun j => post.copied j (by omega)⟩

#print axioms move_exact
#print axioms copyRow_exact

end CVPRelease.DistinctRows
