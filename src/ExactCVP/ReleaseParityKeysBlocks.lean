import ExactCVP.ReleaseParityKeysRow

/-! # Row-major addressing, dirty-memory initialization and the key store -/

namespace CVPRelease.ParityKeys

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open Edge (RowAt TableAt Fits FitsTable ExactRun Log loopLog loopLog_length Observed)
open ScoreRAM (Traced)
open WinnerRAM (Bases)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount,
  addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

open Edge (Outer controlWrites mem_controlWrites cellWrites)
open Chunks (blockLog indirect)

variable {W : Window} {n u p out : ℕ} {s v : Mem} {xs : List (Spec.Coeff n)}

/-- The packer needs no dictionary. Both ends are exclusive. -/
structure PackLayout (W : Window) (p out u n : ℕ) : Prop where
  src : Area W p (u*n)
  dest : Area W out u
  free : Disjoint (rg p (u*n)) (rg out u)

theorem PackLayout.row (h : PackLayout W p out u n) (i : Fin u) :
    Area W (p+i.val*n) n := by
  refine ⟨h.src.high.trans_le (Nat.le_add_right ..), ?_⟩
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left (Edge.row_end i n) p).trans h.src.bound

theorem PackLayout.slot (h : PackLayout W p out u n) (i : Fin u) :
    256 < out+i.val ∧ out+i.val < W.hi :=
  ⟨h.dest.high.trans_le (Nat.le_add_right ..), (Nat.add_lt_add_left i.isLt out).trans_le h.dest.bound⟩

structure PackInput (p out : ℕ) (xs : List (Spec.Coeff n)) (s : Mem) : Prop where
  dim : s 202 = (n : ℤ)
  base : s 217 = (p : ℤ)
  rows : s 210 = (xs.length : ℤ)
  dest : s 211 = (out : ℤ)
  coeff : TableAt s p xs.get

theorem PackInput.keep (h : PackInput p out xs s) (lay : PackLayout W p out xs.length n)
    (fr : SameOutside (packWrites out xs.length) s v) : PackInput p out xs v := by
  have := lay.dest.high
  have keep (a : ℕ) (lo : 202 ≤ a) (hi : a ≤ 217) : v a = s a :=
    fr a (by rw [mem_packWrites]; omega)
  refine ⟨(keep 202 (by decide) (by decide)).trans h.dim,
    (keep 217 (by decide) (by decide)).trans h.base,
    (keep 210 (by decide) (by decide)).trans h.rows,
    (keep 211 (by decide) (by decide)).trans h.dest, fun i j => ?_⟩
  have src := lay.src.high
  have sep := Finset.disjoint_left.mp lay.free (Edge.row_mem p i j)
  rw [mem_rg] at sep
  exact (fr _ (by rw [mem_packWrites]; omega)).trans (h.coeff i j)

theorem init_exact (dest : Area W out u) (rows : s 210 = (u : ℤ)) :
    ∃ v, Traced W (block initOps) s v 2 controlWrites [none, none] ∧ Outer v u := by
  have room := dest.room
  have wu : addrBits u ≤ (W.env 0).width := address_word dest.count
  have one : bitCount (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W initOps s := by
    simp [initOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, rows, wu, one]
    omega
  have writes : writesIn controlWrites initOps s := by
    simp [initOps, writesIn, Named.Op.lower, opWrite, mem_controlWrites]
  refine ⟨_, ⟨ExactRun.ofBlock initOps safe writes, rfl,
    Observed.ops _ (by simp [initOps, Named.Op.lower]) rfl⟩, ?_⟩
  constructor <;> simp [initOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, rows]

/-- The multiply uses the decremented source ID. At zero stride its result
is zero, and the computed base is never dereferenced. -/
theorem address_exact (i : Fin u) (lay : PackLayout W p out u n) (live : Outer s (i.val+1))
    (dim : s 202 = (n : ℤ)) (base : s 217 = (p : ℤ)) :
    ∃ v, Traced W (block addressOps) s v 3 controlWrites [none, none, none] ∧
      Outer v i.val ∧ v 27 = ((p+i.val*n : ℕ) : ℤ) := by
  have room := lay.dest.room
  have hi := (lay.row i).bound
  have bound := i.isLt.trans_le lay.dest.count
  have wi : addrBits i.val ≤ (W.env 0).width := address_word bound.le
  have wp : addrBits p ≤ (W.env 0).width := address_word (by omega)
  have wn : addrBits n ≤ (W.env 0).width := address_word (by omega)
  have wc : bitCount ((i.val : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word bound
  have wo : bitCount ((i.val : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Int.natCast_mul]
    exact address_word (by omega)
  have one : bitCount (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W addressOps s := by
    simp [addressOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, live.one, live.count, dim, base, wi, wp, wn, wc, wo, one]
    omega
  have writes : writesIn controlWrites addressOps s := by
    simp [addressOps, writesIn, Named.Op.lower, opWrite, mem_controlWrites]
  refine ⟨_, ⟨ExactRun.ofBlock addressOps safe writes, rfl,
    Observed.ops _ (by simp [addressOps, Named.Op.lower]) rfl⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    simp [addressOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, live.one,
      live.count, dim, base]

theorem store_exact (i : Fin u) (dest : Area W out u) (live : Outer s i.val)
    (ptr : s 211 = (out : ℤ)) {a : ℤ} (acc : s 22 = a) (wa : bitCount a ≤ (W.env 0).width) :
    ∃ v, Traced W (block storeOps) s v 2 (cellWrites (out+i.val))
      [none, some (.write (out+i.val) a)] ∧ Outer v i.val ∧ v (out+i.val) = a := by
  have low := dest.high
  have hi := dest.bound
  have wi : addrBits i.val ≤ (W.env 0).width := address_word (by omega)
  have wo : addrBits out ≤ (W.env 0).width := address_word (by omega)
  have waddr : bitCount ((out : ℤ)+i.val) ≤ (W.env 0).width := by
    rw [← Int.natCast_add]
    exact address_word (by omega)
  have eff : ((out : ℤ)+i.val).toNat = out+i.val := by omega
  have safe : safeBlock W storeOps s := by
    simp [storeOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, live.count, ptr, acc, eff, wi, wo, wa, waddr]
    omega
  have writes : writesIn (cellWrites (out+i.val)) storeOps s := by
    simp [storeOps, writesIn, Named.Op.lower, opWrite, evalOp, cellWrites, mem_controlWrites,
      Finsupp.update_apply, ptr, live.count, eff]
  refine ⟨_, ⟨ExactRun.ofBlock storeOps safe writes, rfl, ?_⟩, ?_, ?_⟩
  · apply Observed.ops _ (by simp [storeOps, Named.Op.lower])
    simp [storeOps, blockLog, Named.Op.lower, instr, evalOp, indirect, Finsupp.update_apply,
      live.count, ptr, acc, eff]
  · have ne25 : 25 ≠ out+i.val := by omega
    have ne26 : 26 ≠ out+i.val := by omega
    constructor <;> simp [storeOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply,
      live.one, live.count, ptr, eff, ne25, ne26]
  · simp [storeOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, live.count, ptr, acc, eff]

#print axioms PackLayout.row
#print axioms PackLayout.slot
#print axioms PackInput.keep
#print axioms init_exact
#print axioms address_exact
#print axioms store_exact

end CVPRelease.ParityKeys
