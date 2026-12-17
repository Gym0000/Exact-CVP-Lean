import ExactCVP.ReleaseRouteTapeLayout

/-! # Computing the exclusive high address on the RAM -/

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

variable {W : Window} {m : Mem} {q d e B p k u : ℕ} {R : Finset ℕ}

theorem setup_safe (lay : Layout q d e (recordBits B p k) u) (h : Room W q d e B p k u)
    (args : Args m q d e B p k u) : safeBlock W setupOps m := by
  have lo := lay.source
  have hd := h.paths
  have he := h.marks
  have stride := h.stride
  have top := h.tape
  rw [recordBits_eq] at stride top
  have hk : k+1 ≤ (k+1)*(p+1) := Nat.le_mul_of_pos_right (k+1) (Nat.succ_pos p)
  have hp : p+1 ≤ (k+1)*(p+1) := Nat.le_mul_of_pos_left (p+1) (Nat.succ_pos k)
  have w₁ : wordBits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wq : addrBits q ≤ (W.env 0).width := address_word (by omega)
  have wb : addrBits B ≤ (W.env 0).width := address_word (by omega)
  have wp : addrBits p ≤ (W.env 0).width := address_word (by omega)
  have wk : addrBits k ≤ (W.env 0).width := address_word (by omega)
  have wu : addrBits u ≤ (W.env 0).width := address_word (by omega)
  have wd : addrBits d ≤ (W.env 0).width := address_word (by omega)
  have we : addrBits e ≤ (W.env 0).width := address_word (by omega)
  have wlen : wordBits ((k : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]; exact address_word (by omega)
  have wwidth : wordBits ((p : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]; exact address_word (by omega)
  have wpath : wordBits (((k : ℤ)+1)*(p+1)) ≤ (W.env 0).width := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
      address_word (w := W) (i := (k+1)*(p+1)) (by omega)
  have wstride : wordBits ((B : ℤ)+((k : ℤ)+1)*(p+1)) ≤ (W.env 0).width := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using address_word stride
  have wtotal : wordBits (((B : ℤ)+((k : ℤ)+1)*(p+1))*u) ≤ (W.env 0).width := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
      address_word (w := W) (i := (B+(k+1)*(p+1))*u) (by omega)
  simp [setupOps, safeBlock, safeOp, Named.Op.lower, opInstr, opEval, memoryAddresses,
    operands, Finsupp.update_apply, args.width, args.depth, args.mark, args.count,
    args.source, args.paths, args.marks, w₁, wq, wb, wp, wk, wu, wd, we,
    wlen, wwidth, wpath, wstride, wtotal]
  omega

/-- No length or end pointer is supplied as a precomputed argument. -/
theorem setup_exact (lay : Layout q d e (recordBits B p k) u) (h : Room W q d e B p k u)
    (args : Args m q d e B p k u) :
    ∃ v, Checked W (block setupOps) m v 10 work R ∧ Pending v q d e B p k u := by
  have wr : writesIn work setupOps m := by
    simp [setupOps, writesIn, Named.Op.lower, opWrite, mem_work]
  have rd : readsIn (allowed R) setupOps m := by
    simp [setupOps, readsIn, Reads, sources, Named.Op.lower, opInstr, mem_allowed]
  have path := Checked.ops _ (setup_safe lay h args) wr rd
  refine ⟨_, path, args.toShape.keep lay (path.frame.mono work_sub), ?_, ?_, ?_, ?_⟩
  all_goals simp [setupOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
    args.width, args.depth, args.mark, args.count, args.source, args.paths, args.marks, recordBits_eq]

#print axioms setup_exact

end CVPRelease.RouteTape
