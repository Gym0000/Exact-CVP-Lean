import ExactCVP.ReleaseSizePassScatter

/-! # Initializing the backsolve header and maintaining the outer counters -/

namespace CVPRelease.SizePass

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table correction change)
open Edge (ExactRun Observed Log TableAt RowAt FitsTable loopLog)
open ScoreRAM (Traced)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, State → MachineState,
  Program → Code, run → execute
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → opEval,
  writeAddress → writeAddr

variable {W : Window} {s y : Mem} {n w a d k : ℕ} {C : Table n}

/-- The body can modify the cut and target base in the header. -/
def work (d n : ℕ) :=
  BackRAM.writes (d+n*n) n ∪ scatterWrites d n ∪ {211,213}

theorem mem_work {r : ℕ} : r ∈ work d n ↔
    (r = 202 ∨ (20 ≤ r ∧ r < 30) ∨ r = 256) ∨ (235 ≤ r ∧ r < 239) ∨
    r = 211 ∨ r = 213 ∨ (d ≤ r ∧ r < d+n*n+n) := by
  simp only [work, Finset.mem_union, BackRAM.mem_writes, mem_scatter, Finset.mem_insert,
    Finset.mem_singleton]
  omega

theorem work_sub : work d n ⊆ writes d n := by
  intro r hr
  rw [mem_work] at hr
  rw [mem_writes, mem_low]
  omega

theorem select_sub : ({211,213} : Finset ℕ) ⊆ work d n := Finset.subset_union_right

theorem call_sub : BackRAM.writes (d+n*n) n ⊆ work d n :=
  Finset.subset_union_left.trans Finset.subset_union_left

theorem scatter_sub : scatterWrites d n ⊆ work d n :=
  Finset.subset_union_right.trans Finset.subset_union_left

theorem work_ctrl : ctl ∈ work d n := scatter_sub (row_sub (by decide))

/-- All the words held across iterations, including the published end. -/
structure Fixed (a d : ℕ) (C : Table n) (s : Mem) : Prop where
  input : Input a d C s
  one : s 233 = 1
  dim : s 210 = (n : ℤ)
  matrix : s 212 = (a : ℤ)
  scratch : s 214 = ((d+n*n : ℕ) : ℤ)
  stride : s 215 = (n : ℤ)
  flag : s 217 = 0
  front : s 239 = ((d+n*n+n : ℕ) : ℤ)

theorem Fixed.keep (h : Fixed a d C s) (l : Layout W a d n)
    (fr : SameOutside (insert 234 (work d n)) s y) : Fixed a d C y := by
  have := l.dest
  have saved (r : ℕ) (hr : r = 233 ∨ r = 210 ∨ r = 212 ∨ r = 214 ∨ r = 215 ∨
      r = 217 ∨ r = 239) : y r = s r := by
    apply fr
    rw [Finset.mem_insert, mem_work]
    omega
  exact ⟨h.input.keep l (fr.mono (Finset.insert_subset (low_sub (by decide)) work_sub)),
    (saved _ (by decide)).trans h.one, (saved _ (by decide)).trans h.dim,
    (saved _ (by decide)).trans h.matrix, (saved _ (by decide)).trans h.scratch,
    (saved _ (by decide)).trans h.stride, (saved _ (by decide)).trans h.flag,
    (saved _ (by decide)).trans h.front⟩

structure Inv (a d : ℕ) (C : Table n) (k : ℕ) (s : Mem) : Prop where
  fixed : Fixed a d C s
  count : s 234 = (k : ℤ)
  built : Built d C (n-k) s

theorem Inv.keep (h : Inv a d C k s) (l : Layout W a d n)
    (fr : SameOutside (work d n) s y) (unchanged : ∀ r, 256 < r → r < d+n*n → y r = s r) :
    Inv a d C k y := by
  have := l.dest
  exact ⟨h.fixed.keep l (fr.mono (Finset.subset_insert ..)),
    (fr _ (by rw [mem_work]; omega)).trans h.count, h.built.keep l unchanged⟩

theorem Inv.control (h : Inv a d C k s) (l : Layout W a d n) :
    Inv a d C k (s.update ctl 1) := by
  have fr := (SameOutside.refl {ctl} s).update (by decide : ctl ∈ ({ctl} : Finset ℕ)) 1
  apply h.keep l (fr.mono (Finset.singleton_subset_iff.mpr work_ctrl))
  exact fun r hr _ => fr _ (by rw [Finset.mem_singleton]; exact hr.ne')

def initLog : Log := [none,none,none,none,none,none,none,none,none]

theorem init_exact (l : Layout W a d n) (h : Input a d C s) :
    ∃ y, Traced W (block initOps) s y 9 (writes d n) initLog ∧ Inv a d C n y := by
  have room := l.room
  have := l.end
  have := l.gap
  have wn : LinftySVP.Algorithm.addressBits n ≤ (W.env 0).width := address_word l.bound
  have wa : LinftySVP.Algorithm.addressBits a ≤ (W.env 0).width := address_word (by omega)
  have wd : LinftySVP.Algorithm.addressBits d ≤ (W.env 0).width := address_word (by omega)
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have square : wordBits ((n : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have scratch : wordBits ((d : ℤ)+n*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add]
    exact address_word (by omega)
  have safe : safeBlock W initOps s := by
    simp [initOps, safeBlock, safeOp, Named.Op.lower, instr, opEval, operands, memoryAddresses,
      Finsupp.update_apply, h.dim, h.base, h.dest, wn, wa, wd, square, scratch]
    omega
  have wr : writesIn low initOps s := by
    simp [initOps, writesIn, Named.Op.lower, writeAddr, mem_low]
  have path := (ExactRun.ofBlock initOps safe wr).enlarge (low_sub (d := d) (n := n))
  refine ⟨_, ⟨path, rfl, Observed.ops _ (by simp [initOps, Named.Op.lower]) rfl⟩,
    ⟨h.keep l path.frame, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun _ c hc => by omega⟩ <;>
    simp [initOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
      h.dim, h.base, h.dest]

/-- At the head of the body the remaining count is k+1. The code computes
the increasing index j = n-(k+1), which selects both the cut and the column. -/
theorem select_exact (j : Fin n) (idx : j.val = n-(k+1)) (hk : k < n)
    (l : Layout W a d n) (h : Inv a d C (k+1) s) :
    ∃ y, Traced W (block selectOps) s y 2 (work d n) [none,none] ∧ Inv a d C (k+1) y ∧
      BackRAM.Args (BackRAM.columnPorts a (d+n*n) j) n j.val y := by
  have room := l.room
  have := l.end
  have := l.gap
  have eq : (n : ℤ) - (k+1) = j.val := by omega
  have wn : LinftySVP.Algorithm.addressBits n ≤ (W.env 0).width := address_word l.bound
  have wa : LinftySVP.Algorithm.addressBits a ≤ (W.env 0).width := address_word (by omega)
  have wj : LinftySVP.Algorithm.addressBits j.val ≤ (W.env 0).width :=
    address_word (j.isLt.le.trans l.bound)
  have wk : wordBits ((k : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (hk.trans_le l.bound)
  have safe : safeBlock W selectOps s := by
    simp [selectOps, safeBlock, safeOp, Named.Op.lower, instr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, h.fixed.input.dim, h.fixed.input.base, h.count,
      eq, wn, wa, wk, wj]
    omega
  have wr : writesIn {211,213} selectOps s := by
    simp [selectOps, writesIn, Named.Op.lower, writeAddr]
  have path := ExactRun.ofBlock selectOps safe wr
  have inv := h.keep l (path.frame.mono select_sub)
    (fun r hr _ => path.frame _ (by simp; omega))
  refine ⟨_, ⟨path.enlarge select_sub, rfl,
    Observed.ops _ (by simp [selectOps, Named.Op.lower]) rfl⟩, inv, inv.fixed.dim, ?_,
    inv.fixed.matrix, ?_, inv.fixed.scratch, inv.fixed.stride, by simp [BackRAM.columnPorts],
    inv.fixed.flag⟩ <;>
    simp [selectOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
      h.fixed.input.dim, h.fixed.input.base, h.count, eq, BackRAM.columnPorts]

#print axioms init_exact
#print axioms select_exact

end CVPRelease.SizePass
