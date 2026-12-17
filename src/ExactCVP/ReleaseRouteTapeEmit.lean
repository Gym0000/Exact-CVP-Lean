import ExactCVP.ReleaseRouteTapeSetup

/-! # Two physical stores per record

The values being overwritten never have to fit a word budget. The proof
only bounds the source operands and the actual store addresses.
-/

namespace CVPRelease.RouteTape

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open TapeRAM (Resident Reads readsIn sources Accesses)
open Front (Bits cut number readDigit readRecord readList recordBits recordBits_eq)
open LinftySVP.Algorithm.Structured.Op renaming instruction → opInstr, eval → opEval,
  writeAddress → opWrite
open LinftySVP.Algorithm renaming bits → wordBits, addressBits → addrBits, Memory → Mem

variable {W : Window} {m : Mem} {q d e B p k u a : ℕ} {R : Finset ℕ} {α : Type}

structure Dest (m : Mem) (d e u : ℕ) : Prop where
  paths : m 28 = (d : ℤ)
  marks : m 29 = (e : ℤ)
  count : m 27 = (u : ℤ)

theorem emit_exact (lay : Layout q d e (recordBits B p k) (u+1))
    (h : Room W q d e B p k (u+1)) (w : a.size ≤ (W.env 0).width)
    (cur : Dest m d e (u+1)) (res : RecordResult m (q+recordBits B p k*u) a) :
    ∃ v, Checked W (block emitOps) m v 5 (listWrites d e (u+1)) R ∧
      v d = (a : ℤ) ∧ v e = (↑(q+recordBits B p k*u : ℕ) : ℤ) ∧
      Dest v (d+1) (e+1) u ∧ v 20 = (↑(q+recordBits B p k*u : ℕ) : ℤ) := by
  have ld := lay.paths
  have le := lay.marks
  have hd := h.paths
  have he := h.marks
  have top := h.tape
  rw [Nat.mul_succ] at top
  have nd (x : ℕ) (hx : x < 257) : x ≠ d := by omega
  have ne (x : ℕ) (hx : x < 257) : x ≠ e := by omega
  have dn (x : ℕ) (hx : x < 257) : d ≠ x := (nd x hx).symm
  have en (x : ℕ) (hx : x < 257) : e ≠ x := (ne x hx).symm
  have w₁ : wordBits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wd : addrBits d ≤ (W.env 0).width := address_word (by omega)
  have we : addrBits e ≤ (W.env 0).width := address_word (by omega)
  have wc : wordBits ((u : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]; exact address_word (by omega)
  have wa : addrBits a ≤ (W.env 0).width := w
  have wq : wordBits ((q : ℤ)+(recordBits B p k : ℤ)*u) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add]; exact address_word (by omega)
  have safe : safeBlock W emitOps m := by
    simp (disch := decide) [emitOps, safeBlock, safeOp, Named.Op.lower, opInstr, opEval,
      memoryAddresses, operands, Finsupp.update_apply, cur.paths, cur.marks, cur.count,
      res.word, res.start, res.one, nd, ne, w₁, wd, we, wc, wa, wq]
    omega
  have wr : writesIn (listWrites d e (u+1)) emitOps m := by
    simp (disch := decide) [emitOps, writesIn, Named.Op.lower, opWrite, opEval,
      Finsupp.update_apply, cur.paths, cur.marks, nd, mem_listWrites]
  have rd : readsIn (allowed R) emitOps m := by
    simp [emitOps, readsIn, Reads, sources, Named.Op.lower, opInstr, mem_allowed]
  refine ⟨_, Checked.ops _ safe wr rd, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  all_goals simp (disch := decide) [emitOps, evalBlock, Named.Op.lower, opEval,
    Finsupp.update_apply, cur.paths, cur.marks, cur.count, res.word, res.start, res.one,
    nd, ne, dn, en, lay.ne]

/-- At the next guard the pointers have advanced together, and the high
end of the remaining input is exactly the address just emitted. -/
theorem body_exact (f : Bits B → α) {t : Bits (recordBits B p k)}
    (lay : Layout q d e (recordBits B p k) (u+1)) (h : Room W q d e B p k (u+1))
    (cur : Pending m q d e B p k (u+1))
    (tags : TaggedOn m (q+recordBits B p k*u) t (routeCells (q+recordBits B p k*u) B p k)) :
    ∃ v, Checked W bodyText m v (recordTicks p k + 5)
        (listWrites d e (u+1)) (listCells q B p k (u+1)) ∧
      let s := v.update ctl 1
      s d = (RouteWord.route (readRecord p f k t) : ℤ) ∧
      s e = (↑(q+recordBits B p k*u : ℕ) : ℤ) ∧ Pending s q (d+1) (e+1) B p k u := by
  have lo := lay.source
  have top := h.tape
  rw [Nat.mul_succ, ← Nat.add_assoc] at top
  obtain ⟨s, read, result⟩ := record_exact f (by omega) top h.wide cur.head tags
  have dst : Dest s d e (u+1) :=
    ⟨(read.frame 28 (by decide)).trans cur.paths, (read.frame 29 (by decide)).trans cur.marks,
      (read.frame 27 (by decide)).trans cur.count⟩
  obtain ⟨v, put, word, mark, next, stop⟩ :=
    emit_exact (R := listCells q B p k (u+1)) lay h ((route_size f t).trans h.wide) dst result
  have sub : routeCells (q+recordBits B p k*u) B p k ⊆ listCells q B p k (u+1) := by
    rw [listCells]; exact Finset.subset_union_left
  have step := (read.mono (record_sub.trans work_sub) sub).seq put
  have ctrl : ctl ∈ listWrites d e (u+1) := work_sub (by decide)
  have shape := cur.toShape.keep lay (step.frame.update ctrl 1)
  have hd : d ≠ 256 := Nat.ne_of_gt lay.paths
  have he : e ≠ 256 := Nat.ne_of_gt lay.marks
  refine ⟨v, step, ?_, ?_, shape, ?_, ?_, ?_, ?_⟩
  all_goals simp [Finsupp.update_apply, hd, he, word, mark, show ctl = 256 from rfl,
    stop, next.count, next.paths, next.marks]

#print axioms emit_exact
#print axioms body_exact

end CVPRelease.RouteTape
