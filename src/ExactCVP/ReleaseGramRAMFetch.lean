import ExactCVP.ReleaseGramRAMBounds

/-! # The common countdown and two indirect loads -/

namespace CVPRelease.GramRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column dot blend project)
open Edge (ExactRun Fits RowAt)
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits, Memory → Mem,
  Program → Prog, State → RamState, run → ramRun
open LinftySVP.Algorithm.Structured.Op renaming eval → opEval, instruction → opInstruction,
  writeAddress → opWriteAddress

variable {W : Window} {s u : Mem} {p q r m w k : ℕ} {v x y : Column m} {d e l : ℤ}

structure Counter (s : Mem) (k : ℕ) : Prop where
  one : s 20 = 1
  count : s 21 = (k : ℤ)

theorem Counter.control (h : Counter s k) : Counter (s.update ctl 1) k := by
  constructor <;> simp [show ctl = 256 from rfl, Finsupp.update_apply, h.one, h.count]

theorem start_exact (room : 256 < W.hi) (dim : m ≤ W.hi) (count : s 210 = (m : ℤ)) :
    ∃ u, ExactRun W (block startOps) s u 2 scratch ∧ Counter u m := by
  have wm : addrBits m ≤ (W.env 0).width := address_word dim
  have one : ramBits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W startOps s := by
    simp [startOps, safeBlock, safeOp, Named.Op.lower, opInstruction, opEval, operands,
      memoryAddresses, Finsupp.update_apply, count, wm, one]
    omega
  have writes : writesIn scratch startOps s := by
    simp [startOps, writesIn, Named.Op.lower, opWriteAddress, mem_scratch]
  refine ⟨_, ExactRun.ofBlock startOps safe writes, ?_⟩
  constructor <;> simp [startOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, count]

theorem dotInit_exact (room : 256 < W.hi) (dim : m ≤ W.hi) (count : s 210 = (m : ℤ)) :
    ∃ u, ExactRun W (block dotInit) s u 3 dotWrites ∧ Counter u m ∧ u 220 = 0 := by
  have wm : addrBits m ≤ (W.env 0).width := address_word dim
  have one : ramBits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have zero : ramBits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W dotInit s := by
    simp [dotInit, startOps, safeBlock, safeOp, Named.Op.lower, opInstruction, opEval, operands,
      memoryAddresses, Finsupp.update_apply, count, wm, one, zero]
    omega
  have writes : writesIn dotWrites dotInit s := by
    simp [dotInit, startOps, writesIn, Named.Op.lower, opWriteAddress, mem_dotWrites]
  refine ⟨_, ExactRun.ofBlock dotInit safe writes, ⟨?_, ?_⟩, ?_⟩ <;>
    simp [dotInit, startOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, count]

structure Fetched (s : Mem) (k q : ℕ) (a b : ℤ) : Prop extends Counter s k where
  pivot : s 22 = a
  addr : s 23 = ((q+k : ℕ) : ℤ)
  other : s 24 = b

/-- Both passes use this same instruction sequence. Only the two values at
the selected index are required, so earlier stores need no input bound. -/
theorem fetch_exact {a b : ℤ} (B : Fin 256) (hb : 24 < B.val) (i : Fin m)
    (lay : Edge.RowLayout W p q m) (pivot : s 211 = (p : ℤ)) (other : s B.val = (q : ℤ))
    (live : Counter s (i.val+1)) (va : s (p+i.val) = a) (vb : s (q+i.val) = b)
    (wa : ramBits a ≤ (W.env 0).width) (wb : ramBits b ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block (fetchOps B)) s u 5 scratch ∧ Fetched u i.val q a b := by
  obtain ⟨⟨lp, hp⟩, ⟨lq, hq⟩⟩ := lay.addresses i
  have bound := B.isLt
  have wp : addrBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wq : addrBits q ≤ (W.env 0).width := address_word (i := q) (by omega)
  have wi : addrBits i.val ≤ (W.env 0).width := address_word (i := i.val) (by omega)
  have wc : ramBits ((i.val : ℤ) + 1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have one : ramBits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have ap : ramBits ((p : ℤ) + i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hp.le
  have aq : ramBits ((q : ℤ) + i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hq.le
  have ep : ((p : ℤ) + i.val).toNat = p + i.val := by omega
  have eq : ((q : ℤ) + i.val).toNat = q + i.val := by omega
  have p21 : p + i.val ≠ 21 := by omega
  have p22 : p + i.val ≠ 22 := by omega
  have p23 : p + i.val ≠ 23 := by omega
  have q21 : q + i.val ≠ 21 := by omega
  have q22 : q + i.val ≠ 22 := by omega
  have q23 : q + i.val ≠ 23 := by omega
  have b21 : B.val ≠ 21 := by omega
  have b22 : B.val ≠ 22 := by omega
  have safe : safeBlock W (fetchOps B) s := by
    simp [fetchOps, safeBlock, safeOp, Named.Op.lower, opInstruction, opEval, operands,
      memoryAddresses, Finsupp.update_apply, live.one, live.count, pivot, other, b21, b22,
      ep, eq, p21, p22, p23, q21, q22, q23, va, vb, wa, wb, wp, wq, wi, wc, one, ap, aq]
    omega
  have writes : writesIn scratch (fetchOps B) s := by
    simp [fetchOps, writesIn, Named.Op.lower, opWriteAddress, mem_scratch]
  refine ⟨_, ExactRun.ofBlock (fetchOps B) safe writes, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp [fetchOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, live.one,
      live.count, pivot, other, b21, b22, ep, eq, p21, p22, p23, q21, q22, q23, va, vb]

#print axioms fetch_exact

end CVPRelease.GramRAM
