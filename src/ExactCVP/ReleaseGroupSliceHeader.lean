import ExactCVP.ReleaseGroupSliceCode

/-! # Charged indirect descriptor reads and gather register setup -/

namespace CVPRelease.GroupSlice

open LinftySVP.Algorithm (Memory bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)
open StableLast (Area)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {W : Window} {s v : Memory} {r g m j a k p d src dst c : ℕ} {B : Bases}

theorem index_exact (area : Area W d (2*g)) (hj : j < g)
    (base : s 204 = (d : ℤ)) (index : s 209 = (j : ℤ)) :
    ∃ v, ExactRun W (block indexOps) s v 3 {23,215} ∧
      v 215 = ((d+2*j : ℕ) : ℤ) ∧ v 23 = 1 := by
  have lim := area.bound
  have room := area.room
  have wd : addressBits d ≤ (W.env 0).width := address_word (by omega)
  have wj : addressBits j ≤ (W.env 0).width := address_word (by omega)
  have ww := GroupOrder.plus_width (w := W) (x := j) (y := j) (by omega)
  have one : bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W indexOps s := by
    simp [indexOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, base, index, wd, wj, ww, one]
    omega
  have wr : writesIn {23,215} indexOps s := by
    simp [indexOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_, ?_⟩ <;>
    simp [indexOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, base, index, two_mul]

/-- Register 214 holds the original descriptor base while 204 is borrowed. -/
structure Loaded (B : Bases) (a k : ℕ) (v : Memory) : Prop where
  stream : v 204 = ((B.sorted+a : ℕ) : ℤ)
  count : v 22 = (k : ℤ)
  saved : v 214 = (B.desc : ℤ)
  stride : v 215 = 2
  start : v 216 = (a : ℤ)

theorem read_exact (lo : 256 < p) (hi : p+1 < W.hi)
    (sorted : B.sorted+a+k ≤ W.hi) (desc : B.desc ≤ W.hi)
    (base : s 204 = (B.desc : ℤ)) (ids : s 201 = (B.sorted : ℤ))
    (addr : s 215 = (p : ℤ)) (unit : s 23 = 1)
    (start : s p = (a : ℤ)) (count : s (p+1) = (k : ℤ)) :
    ∃ v, ExactRun W (block readOps) s v 6 headRegs ∧ Loaded B a k v := by
  have wp : addressBits p ≤ (W.env 0).width := address_word (by omega)
  have wn : bits ((p : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word hi.le
  have wd : addressBits B.desc ≤ (W.env 0).width := address_word desc
  have ws : addressBits B.sorted ≤ (W.env 0).width := address_word (by omega)
  have wa : addressBits a ≤ (W.env 0).width := address_word (by omega)
  have wk : addressBits k ≤ (W.env 0).width := address_word (by omega)
  have one : bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have two : bits 2 ≤ (W.env 0).width := address_word (i := 2) (by omega)
  have next : ((p : ℤ)+1).toNat = p+1 := by omega
  have ne (i : ℕ) (h : i ≤ 256) : p+1 ≠ i := by omega
  have safe : safeBlock W readOps s := by
    simp [readOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, base, ids, addr, unit, start, count, next, ne,
      wp, wn, wd, ws, wa, wk, one, two]
    omega
  have wr : writesIn headRegs readOps s := by
    simp [readOps, writesIn, Named.Op.lower, writeAddress, headRegs]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp [readOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      base, ids, addr, unit, start, count, next, ne]

theorem header_exact {is : List (Fin r)} (l : Layout W B r g m c)
    (args : Args B r m j s) (h : Slice B g j a is s) :
    ∃ v, ExactRun W header s v 9 headRegs ∧ Loaded B a is.length v := by
  obtain ⟨u, first, ptr, one⟩ := index_exact l.desc h.index args.desc args.index
  have hi := l.desc.bound
  have lo := l.desc.high
  have bound := l.sorted.bound
  have endSlice := h.bound
  have idx := h.index
  have keep (p : ℕ) (hp : 256 < p) : u p = s p :=
    first.frame p (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  obtain ⟨z, last, done⟩ := read_exact (W := W) (B := B) (p := B.desc+2*j) (a := a) (k := is.length)
    (by omega) (by omega) (by omega) (by omega)
    ((first.frame _ (by decide)).trans args.desc) ((first.frame _ (by decide)).trans args.sorted)
    ptr one ((keep _ (by omega)).trans h.start) ((keep _ (by omega)).trans h.count)
  exact ⟨z, (first.enlarge (show _ ⊆ headRegs by decide)).seq last, done⟩

theorem restore_exact (room : 256 < W.hi) (bound : d ≤ W.hi) (saved : s 214 = (d : ℤ)) :
    ∃ v, ExactRun W (block restoreOps) s v 2 {23,204} ∧ v 204 = (d : ℤ) := by
  have wd : addressBits d ≤ (W.env 0).width := address_word bound
  have one : bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W restoreOps s := by
    simp [restoreOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, saved, wd, one]
    omega
  have wr : writesIn {23,204} restoreOps s := by
    simp [restoreOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  simp [restoreOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, saved]

/-- Install only the three changing gather arguments. Count and stream
are shared by all three calls, including the final two-column call. -/
theorem bind_exact (x y z : Fin 256) (hx : 220 ≤ x.val) (hy : 220 ≤ y.val)
    (hz : z.val = 210 ∨ z.val = 215) (room : 256 < W.hi)
    (hs : src ≤ W.hi) (hd : dst ≤ W.hi) (hp : p ≤ W.hi)
    (source : s x.val = (src : ℤ)) (dest : s y.val = (dst : ℤ))
    (dim : s z.val = (p : ℤ)) :
    ∃ v, ExactRun W (block (bindOps x y z)) s v 4 {23,217,218,219} ∧
      v 218 = (src : ℤ) ∧ v 217 = (dst : ℤ) ∧ v 219 = (p : ℤ) := by
  have ws : addressBits src ≤ (W.env 0).width := address_word hs
  have wd : addressBits dst ≤ (W.env 0).width := address_word hd
  have wp : addressBits p ≤ (W.env 0).width := address_word hp
  have one : bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have nx (i : ℕ) (h : i < 220) : x.val ≠ i := by omega
  have ny (i : ℕ) (h : i < 220) : y.val ≠ i := by omega
  have nz (i : ℕ) (h : i = 23 ∨ 217 ≤ i) : z.val ≠ i := by omega
  have safe : safeBlock W (bindOps x y z) s := by
    simp [bindOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, nx, ny, nz, source, dest, dim, ws, wd, wp, one]
    omega
  have wr : writesIn {23,217,218,219} (bindOps x y z) s := by
    simp [bindOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_, ?_, ?_⟩ <;>
    simp [bindOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, nx, ny, nz,
      source, dest, dim]

#print axioms indexOps
#print axioms readOps
#print axioms bindOps
#print axioms restoreOps
#print axioms header_exact
#print axioms bind_exact

end CVPRelease.GroupSlice
