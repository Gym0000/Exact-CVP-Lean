import ExactCVP.ReleaseBackRAMLayout

/-! # Countdown initialization, row addressing and the two scalar loads -/

namespace CVPRelease.BackRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec)
open Edge (ExactRun Observed Log edgeWrites mem_edgeWrites)
open ScoreRAM (Traced)
open Chunks (blockLog indirect)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → opEval,
  writeAddress → writeAddr

open LinftySVP.Algorithm renaming addressBits → addrBits

variable {W : Window} {s : Mem} {p : Ports} {n k : ℕ}
  {A : Table n} {b o : Vec n}

theorem start_exact (l : Layout W p n) (hk : k ≤ n) (args : Args p n k s) (live : Live p n 0 s) :
    ∃ y, Traced W (block startOps) s y 1 scratch [none] ∧ Live p n k y := by
  have room := l.room
  have wk : addrBits k ≤ (W.env 0).width := address_word (hk.trans l.bound)
  have one : wordBits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W startOps s := by
    simp [startOps, safeBlock, safeOp, Named.Op.lower, instr, operands,
      memoryAddresses, args.cut, live.one, wk, one]
    omega
  have wr : writesIn scratch startOps s := by
    simp [startOps, writesIn, Named.Op.lower, writeAddr, mem_scratch]
  refine ⟨_, ⟨ExactRun.ofBlock startOps safe wr, rfl,
    Observed.ops _ (by simp [startOps, Named.Op.lower]) rfl⟩, ?_⟩
  constructor <;> simp [startOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
    args.cut, live.one, live.ptr, live.dim]

theorem address_exact (i : Fin n) (l : Layout W p n) (args : Args p n k s)
    (h : Live p n (i.val+1) s) :
    ∃ y, Traced W (block ScoreRAM.rowOps) s y 3 scratch [none,none,none] ∧
      Live p n i.val y ∧ y 27 = ((p.matrix+i.val*n : ℕ) : ℤ) := by
  have room := l.room
  have := (l.row i).pEnd
  have wp : addrBits p.matrix ≤ (W.env 0).width := address_word (i := p.matrix) (by omega)
  have wn : addrBits n ≤ (W.env 0).width := address_word l.bound
  have wi : addrBits i.val ≤ (W.env 0).width := address_word (i := i.val) (by omega)
  have wc : wordBits ((i.val : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have wo : wordBits ((i.val : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have one : wordBits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W ScoreRAM.rowOps s := by
    simp [ScoreRAM.rowOps, safeBlock, safeOp, Named.Op.lower, instr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, args.matrix, h.count, h.dim, h.one, wp, wn, wi,
      wc, wo, one]
    omega
  have wr : writesIn scratch ScoreRAM.rowOps s := by
    simp [ScoreRAM.rowOps, writesIn, Named.Op.lower, writeAddr, mem_scratch]
  refine ⟨_, ⟨ExactRun.ofBlock ScoreRAM.rowOps safe wr, rfl,
    Observed.ops _ (by simp [ScoreRAM.rowOps, Named.Op.lower]) rfl⟩, ⟨?_,?_,?_,?_⟩, ?_⟩ <;>
    simp [ScoreRAM.rowOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
      args.matrix, h.count, h.dim, h.one, h.ptr]

def readLog (p : Ports) (i : Fin n) (d t : ℤ) : Log :=
  [none, some (.read (p.matrix+i.val*n+i.val) d), none, none,
    some (.read (p.target+i.val*p.stride) t)]

/-- Both effective addresses are computed afresh, including the target
multiply by the physical stride. A target read can repeat a matrix read. -/
theorem read_exact (i : Fin n) (l : Layout W p n) (h : Input p k A b o s)
    (count : s 26 = (i.val : ℤ)) (ptr : s 27 = ((p.matrix+i.val*n : ℕ) : ℤ))
    (wd : wordBits (A i i) ≤ (W.env 0).width) (wt : wordBits (b i) ≤ (W.env 0).width)
    (ws : wordBits (p.stride : ℤ) ≤ (W.env 0).width) :
    ∃ y, Traced W (block readOps) s y 5 edgeWrites (readLog p i (A i i) (b i)) ∧
      y 23 = A i i ∧ y 24 = b i ∧ y 22 = s 22 := by
  obtain ⟨dl, dh⟩ := ((l.row i).addresses i).1
  obtain ⟨tl, th, _⟩ := l.targetOK i
  have wp : addrBits (p.matrix+i.val*n) ≤ (W.env 0).width :=
    address_word (i := p.matrix+i.val*n) (by omega)
  have wq : addrBits p.target ≤ (W.env 0).width := address_word (i := p.target) (by omega)
  have wi : addrBits i.val ≤ (W.env 0).width := address_word (i := i.val) (by omega)
  have wstr : addrBits p.stride ≤ (W.env 0).width := ws
  have wo : addrBits (i.val*p.stride) ≤ (W.env 0).width :=
    address_word (i := i.val*p.stride) (by omega)
  have wa : addrBits (p.matrix+i.val*n+i.val) ≤ (W.env 0).width := address_word dh.le
  have wb : addrBits (p.target+i.val*p.stride) ≤ (W.env 0).width := address_word th.le
  have nd : p.matrix+i.val*n+i.val ≠ 23 := by omega
  have nt : p.target+i.val*p.stride ≠ 23 := by omega
  have nu : p.target+i.val*p.stride ≠ 24 := by omega
  have safe : safeBlock W readOps s := by
    simp [readOps, safeBlock, safeOp, Named.Op.lower, instr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, h.args.target, h.args.stride, count, ptr,
      -Int.natCast_mul, -Int.natCast_add, ← Nat.cast_mul, ← Nat.cast_add, nd, nt, nu,
      h.matrix i i, h.target i, wd, wt, wp, wq,
      wi, wstr, wo, wa, wb]
    omega
  have wr : writesIn edgeWrites readOps s := by
    simp [readOps, writesIn, Named.Op.lower, writeAddr, mem_edgeWrites]
  have obs : Observed (block readOps) s (readLog p i (A i i) (b i)) := by
    apply Observed.ops _ (by simp [readOps, Named.Op.lower])
    simp [readOps, readLog, blockLog, Named.Op.lower, instr, opEval, indirect,
      Finsupp.update_apply, h.args.target, h.args.stride, count, ptr, -Int.natCast_mul, -Int.natCast_add,
      ← Nat.cast_mul,
      ← Nat.cast_add, nd, nt, nu, h.matrix i i, h.target i]
  refine ⟨_, ⟨ExactRun.ofBlock readOps safe wr, rfl, obs⟩, ?_, ?_, ?_⟩ <;>
    simp [readOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, h.args.target,
      h.args.stride, count, ptr, -Int.natCast_mul, -Int.natCast_add, ← Nat.cast_mul, ← Nat.cast_add,
      nd, nt, nu, h.matrix i i,
      h.target i]

#print axioms address_exact
#print axioms read_exact

end CVPRelease.BackRAM
