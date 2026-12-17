import ExactCVP.ReleaseHashBlockFacts

/-! # A charged indirect read, signed hash and indirect write -/

namespace CVPRelease.HashBlock

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPRelease.Edge (ExactRun)

variable {W : Window} {m u : Memory} {P D r l B p i q k a : ℕ} {g s : ℤ}

/-- Common registers, installed once and preserved by all three calls. -/
structure HashRegs (P D r l : ℕ) (m : Memory) : Prop where
  modulus : m 29 = blocks P * (D : ℤ)
  denom : m 214 = (D : ℤ)
  multiplier : m 215 = (r : ℤ)
  shift : m 242 = (2 : ℤ)^l

theorem HashRegs.keep (h : HashRegs P D r l m) (fr : SameOutside {40} m u) :
    HashRegs P D r l u :=
  ⟨(fr _ (by simp)).trans h.modulus, (fr _ (by simp)).trans h.denom,
    (fr _ (by simp)).trans h.multiplier, (fr _ (by simp)).trans h.shift⟩

/-- Both terms of the effective address are themselves inside the window. -/
theorem read_exact (src off : Fin 256) (lo : 256 < p) (hi : p+i < W.hi)
    (ptr : m src.val = (p : ℤ)) (index : m off.val = (i : ℤ))
    (data : m (p+i) = (a : ℤ)) (wa : bits (a : ℤ) ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block (readOps src off)) m u 2 {40} ∧ u 40 = (a : ℤ) := by
  have wp : addressBits p ≤ (W.env 0).width := address_word (by omega)
  have wi : addressBits i ≤ (W.env 0).width := address_word (by omega)
  have ws : bits ((p : ℤ) + i) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hi.le
  have addr : ((p : ℤ)+i).toNat = p+i := by omega
  have ne : p+i ≠ 40 := by omega
  have w : addressBits a ≤ (W.env 0).width := wa
  have safe : safeBlock W (readOps src off) m := by
    simp [readOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, ptr, index, addr, ne, data, wp, wi, ws, w]
    omega
  have wr : writesIn {40} (readOps src off) m := by
    simp [readOps, writesIn, Named.Op.lower, Op.writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  simp [readOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    ptr, index, addr, ne, data]

/-- The remainder is Euclidean even on the negative product path.
The width certificate covers the shift, signed difference, product,
modulus, remainder and quotient independently. -/
theorem hash_exact (goal test : Fin 256) (ng : goal.val ≠ 40) (ns : test.val ≠ 40)
    (room : 256 < W.hi) (h : HashBounds W P D r l B) (reg : HashRegs P D r l m)
    (data : m 40 = (a : ℤ)) (goalVal : m goal.val = g) (testVal : m test.val = s)
    (wa : bits (a : ℤ) ≤ B) (wg : bits g ≤ B) (ws : bits s ≤ B) :
    ∃ u, ExactRun W (block (hashOps goal test)) m u 6 {40} ∧
      u 40 = valueAt P D r l a g s := by
  have wide := h.space
  have aBits : addressBits a ≤ B := wa
  have dBits : addressBits D ≤ B := h.denom
  have rBits : addressBits r ≤ B := h.multiplier
  have sh := h.shift
  have md := h.modulus
  have div := (div_bits (a : ℤ) (2^l)).trans wa
  have sub := bits_sub_bound _ _ div wg
  have mul := (bits_mul_bound _ _).trans (Nat.add_le_add h.multiplier sub)
  have rem := (mod_bits ((r : ℤ) * ((a : ℤ) / 2^l - g)) h.pos).trans md
  have quo := (div_bits _ (D : ℤ)).trans rem
  have safe : safeBlock W (hashOps goal test) m := by
    simp [hashOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, ng, ns, reg.shift, reg.multiplier, reg.denom,
      reg.modulus, data, goalVal, testVal]
    omega
  have wr : writesIn {40} (hashOps goal test) m := by
    simp [hashOps, writesIn, Named.Op.lower, Op.writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  simp [hashOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, ng, ns,
    reg.shift, reg.multiplier, reg.denom, reg.modulus, data, goalVal, testVal,
    valueAt, high, shift_value]

theorem write_exact (dst : Fin 256) (lo : 256 < q) (hi : q+k < W.hi)
    (ptr : m dst.val = (q : ℤ)) (index : m 30 = (k : ℤ))
    (data : m 40 = s) (ws : bits s ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block (writeOps dst)) m u 2 {41,q+k} ∧ u (q+k) = s := by
  have wq : addressBits q ≤ (W.env 0).width := address_word (by omega)
  have wk : addressBits k ≤ (W.env 0).width := address_word (by omega)
  have wt : bits ((q : ℤ) + k) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hi.le
  have addr : ((q : ℤ)+k).toNat = q+k := by omega
  have safe : safeBlock W (writeOps dst) m := by
    simp [writeOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, ptr, index, addr, data, wq, wk, wt, ws]
    omega
  have wr : writesIn {41,q+k} (writeOps dst) m := by
    simp [writeOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval,
      Finsupp.update_apply, ptr, index, addr]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  simp [writeOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, ptr, index,
    data, addr]

/-- The ten-instruction path can clobber only the two temporaries and
the addressed output. The previous contents of all three are arbitrary. -/
theorem cell_exact (src off dst goal test : Fin 256)
    (nd : dst.val ≠ 40) (ng : goal.val ≠ 40) (ns : test.val ≠ 40)
    (lo : 256 < p) (hi : p+i < W.hi) (outLo : 256 < q) (outHi : q+k < W.hi)
    (h : HashBounds W P D r l B) (reg : HashRegs P D r l m)
    (ptr : m src.val = (p : ℤ)) (index : m off.val = (i : ℤ))
    (out : m dst.val = (q : ℤ)) (count : m 30 = (k : ℤ))
    (goalVal : m goal.val = g) (testVal : m test.val = s)
    (data : m (p+i) = (a : ℤ)) (wa : bits (a : ℤ) ≤ B) (wg : bits g ≤ B) (ws : bits s ≤ B) :
    ∃ u, ExactRun W (cell src off dst goal test) m u 10 {40,41,q+k} ∧
      u (q+k) = valueAt P D r l a g s := by
  have wide := h.space
  obtain ⟨v, load, arg⟩ := read_exact src off lo hi ptr index data (wa.trans (by omega))
  obtain ⟨t, hashPath, result⟩ := hash_exact goal test ng ns (by omega) h (reg.keep load.frame) arg
    ((load.frame _ (by simpa using ng)).trans goalVal)
    ((load.frame _ (by simpa using ns)).trans testVal) wa wg ws
  have same := load.frame.trans hashPath.frame
  obtain ⟨u, put, stored⟩ := write_exact dst outLo outHi
    ((same _ (by simpa using nd)).trans out) ((same _ (by simp)).trans count)
    result ((value_bits h a ws).trans wide)
  have sub : ({40} : Finset ℕ) ⊆ {40,41,q+k} := by simp
  exact ⟨u, (load.enlarge sub).seq ((hashPath.enlarge sub).seq
    (put.enlarge (Finset.subset_insert ..))), stored⟩

end CVPRelease.HashBlock

#print axioms CVPRelease.HashBlock.hash_exact
#print axioms CVPRelease.HashBlock.cell_exact
