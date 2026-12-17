import ExactCVP.ReleaseRectSetupSpace
import ExactCVP.ReleaseRectSetupSide

/-! # Physical publication of the search and decoder interfaces -/
namespace CVPRelease.RectSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)
open CVP.Parameters renaming block → exponent

open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → writeAddr

variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}

def Zeros (m : Memory) : Prop := m 105 = 0 ∧ m 106 = 0 ∧ m 107 = 0

theorem schedule_exact (s : Space p n a b c d q) (r : Room W p n a b c d)
    (port : Ports p n a b c d m) (side : m 21 = ((2^exponent n : ℕ) : ℤ)) :
    ∃ u, ExactRun W scheduleText m u 13 writes ∧
      ScheduleRAM.Inputs (p.search n) a b c d (2^exponent n) u ∧ Zeros u := by
  have high := r.high
  have zero : bits 0 ≤ (W.env 0).width := Nat.zero_le _
  have wa := RecoverRows.addr (W := W) r.lenX
  have wb := RecoverRows.addr (W := W) r.lenY
  have wc := RecoverRows.addr (W := W) r.lenZ
  have wd := RecoverRows.addr (W := W) r.stride
  have safe : safeBlock W dimOps m := by
    simp [dimOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, port.lenX, port.lenY, port.lenZ,
      port.stride, side, wa, wb, wc, wd, zero, r.side]
    omega
  have wr : writesIn writes dimOps m := by
    simp [dimOps, writesIn, Named.Op.lower, writeAddr, mem_writes]
  have first := ExactRun.ofBlock _ safe wr
  have u := port.keep first.frame
  have wf := RecoverRows.addr (W := W) r.top
  have wn := RecoverRows.addr (W := W) r.rank
  have safe' : safeBlock W ptrOps (evalBlock dimOps m) := by
    simp [ptrOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, u.x, u.y, u.z, u.rank, u.free,
      zero, r.addr s.x, r.addr s.y, r.addr s.z, wf, wn]
    omega
  have wr' : writesIn writes ptrOps (evalBlock dimOps m) := by
    simp [ptrOps, writesIn, Named.Op.lower, writeAddr, mem_writes]
  refine ⟨_, first.seq (ExactRun.ofBlock _ safe' wr'), ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩, ?_⟩
  all_goals simp [dimOps, ptrOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply,
    port.lenX, port.lenY, port.lenZ, port.stride, side, port.x, port.y, port.z,
    port.rank, port.free, Bank.search, Zeros]

def headerWrites := insert 22 (rg 258 7)

theorem mem_headerWrites {i : ℕ} :
    i ∈ headerWrites ↔ i = 22 ∨ 258 ≤ i ∧ i < 265 := by
  rw [headerWrites, Finset.mem_insert, mem_rg]

theorem header_sub : headerWrites ⊆ writes := by
  intro i h
  rw [mem_headerWrites] at h
  rw [mem_writes]
  omega

theorem header_exact (s : Space p n a b c d q) (r : Room W p n a b c d)
    (port : Ports p n a b c d m) :
    ∃ u, ExactRun W headerText m u 14 headerWrites ∧ RecoverRows.Header p.decoder n u := by
  have high := r.high
  have small : 9 ≤ (W.env 0).width := address_word (i := 265) high
  have wn := RecoverRows.addr (W := W) r.rank
  have safe : safeBlock W firstOps m := by
    simp [firstOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, port.rank, port.coeff, port.mid, port.diff,
      wn, r.addr s.coeff, r.addr s.mid, r.addr s.diff]
    repeat' apply And.intro
    all_goals first | exact small | omega
  have wr : writesIn headerWrites firstOps m := by
    simp [firstOps, writesIn, Named.Op.lower, writeAddr, evalOp, Finsupp.update_apply,
      mem_headerWrites]
  have first := ExactRun.ofBlock _ safe wr
  have u := port.keep (first.frame.mono header_sub)
  have wf := RecoverRows.addr (W := W) r.top
  have safe' : safeBlock W lastOps (evalBlock firstOps m) := by
    simp [lastOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, u.other, u.shift, u.free,
      r.addr s.other, r.addr s.shift, wf]
    repeat' apply And.intro
    all_goals first | exact small | omega
  have wr' : writesIn headerWrites lastOps (evalBlock firstOps m) := by
    simp [lastOps, writesIn, Named.Op.lower, writeAddr, evalOp, Finsupp.update_apply,
      mem_headerWrites]
  refine ⟨_, first.seq (ExactRun.ofBlock _ safe' wr'), ?_⟩
  constructor <;> simp [firstOps, lastOps, evalBlock, Named.Op.lower, evalOp,
    Finsupp.update_apply, port.rank, port.coeff, port.mid, port.diff, port.other,
    port.shift, port.free, Bank.decoder]

structure Published (p : Bank) (n a b c d : ℕ) (u : Memory) : Prop where
  inputs : ScheduleRAM.Inputs (p.search n) a b c d (2^exponent n) u
  zeros : Zeros u
  header : RecoverRows.Header p.decoder n u

theorem exact_run (s : Space p n a b c d q) (r : Room W p n a b c d)
    (port : Ports p n a b c d m) :
    ∃ u, ExactRun W text m u (ticks n) writes ∧ Published p n a b c d u := by
  obtain ⟨v, step, side⟩ := side_exact r.high r.rank r.wide port.rank
  have pow := step.enlarge (F := writes)
    (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
  have kept := port.keep pow.frame
  obtain ⟨z, set, input, zero⟩ := schedule_exact s r kept side
  obtain ⟨u, put, hd⟩ := header_exact s r (kept.keep set.frame)
  have same (i : ℕ) (lo : 100 ≤ i) (up : i ≤ 111) :=
    put.frame i (by rw [mem_headerWrites]; omega)
  refine ⟨_, pow.seq (set.seq (put.enlarge header_sub)),
    input.keep (fun j _ => same j (by omega) (by omega)), ?_, hd⟩
  unfold Zeros
  rw [same 105 (by decide) (by decide), same 106 (by decide) (by decide),
    same 107 (by decide) (by decide)]
  exact zero

#print axioms schedule_exact
#print axioms header_exact
#print axioms exact_run

end CVPRelease.RectSetup
