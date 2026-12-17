import ExactCVP.ReleaseKernelRAMArithmetic

/-! # Two equality tests and the four control paths through a cell -/

namespace CVPRelease.KernelRAM

open LinftySVP.Algorithm (Memory bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GDD.External.GFH (Residues)
open Edge (ExactRun)

variable {W : Window} {s u : Memory} {p q n P : ℕ} {z : Residues n P}

variable {j : ℕ} {c : ℤ}

structure Tests (W : Window) (i k : Fin n) (j : ℕ) (s : Memory) : Prop where
  row : 0 < s 50 ↔ i.val ≠ j
  diag : 0 < s 51 ↔ i ≠ k
  rowBits : bits (s 50) ≤ (W.env 0).width
  diagBits : bits (s 51) ≤ (W.env 0).width

theorem difference {a b : ℕ} (l : Layout W p q n) (ha : a ≤ n) (hb : b ≤ n) :
    bits ((a : ℤ) - b) ≤ (W.env 0).width ∧
    bits (((a : ℤ) - b) * (a - (b : ℤ))) ≤ (W.env 0).width ∧
    (0 < ((a : ℤ) - b) * (a - (b : ℤ)) ↔ a ≠ b) := by
  have bound : ((a : ℤ) - b).natAbs ≤ n := by omega
  have sq : (((a : ℤ) - b) * (a - (b : ℤ))).natAbs ≤ n*n := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul bound bound
  refine ⟨(Nat.size_le_size bound).trans (address_word l.rank),
    (Nat.size_le_size sq).trans (address_word l.square), ?_⟩
  rw [← pow_two, sq_pos_iff]
  omega

theorem compare_exact (i k : Fin n) (l : Layout W p q n) (row : s 47 = i.val)
    (col : s 48 = k.val) (pivot : s 227 = j) (hj : j ≤ n) :
    ∃ u, ExactRun W (block compareOps) s u 4 {50,51} ∧ Tests W i k j u := by
  have room := l.room
  have wi : addressBits i.val ≤ (W.env 0).width := address_word (i.isLt.le.trans l.rank)
  have wk : addressBits k.val ≤ (W.env 0).width := address_word (k.isLt.le.trans l.rank)
  have wj : addressBits j ≤ (W.env 0).width := address_word (hj.trans l.rank)
  obtain ⟨wr,sr,tr⟩ := difference l i.isLt.le hj
  obtain ⟨wd,sd,td⟩ := difference l i.isLt.le k.isLt.le
  have safe : safeBlock W compareOps s := by
    simp [compareOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, row, col, pivot]
    omega
  have written : writesIn {50,51} compareOps s := by
    simp [compareOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock compareOps safe written, ?_⟩
  constructor <;> simp only [compareOps, evalBlock, Named.Op.lower, bank_address_zero,
    eval, Finsupp.update_apply] <;> simp [row, col, pivot, tr, td, sr, sd, Fin.ext_iff]

theorem constant (r : Fin 256) (x : ℤ) {E : Finset ℕ} (room : 256 < W.hi)
    (wr : r.val ∈ E) (small : bits x ≤ (W.env 0).width) :
    ExactRun W (.atom (.const r x)) s (s.update r.val x) 1 E := by
  have safe : safeOp W s ((Named.Op.const r x).lower bank 0) := by
    simp [safeOp, Named.Op.lower, instruction, operands, memoryAddresses, small]
    omega
  have written : ((Named.Op.const r x).lower bank 0).writeAddress s ∈ E := by
    simpa [Named.Op.lower, writeAddress] using wr
  have t := Build.Trace.atom _ (by simp [Named.Op.lower]) safe written
  simp only [Named.Op.lower, bank_address_zero, eval] at t
  exact ⟨t.steps, t.frame, t.writes⟩

theorem pivot_diagonal (room : 256 < W.hi) (one : s 45 = 1) (modulus : s 221 = P)
    (hw : width P.size ≤ W.width) :
    ∃ u, ExactRun W (.atom (.mul 49 221 45)) s u 1 localWrites ∧ u 49 = P := by
  let op : Named.Op (Fin 256) := .mul 49 221 45
  have wp := modBits hw
  have wo : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeOp W s (op.lower bank 0) := by
    simp [op, safeOp, Named.Op.lower, instruction, operands, memoryAddresses, one, modulus]
    omega
  have written : (op.lower bank 0).writeAddress s ∈ localWrites := by
    simp [op, Named.Op.lower, writeAddress, localWrites]
  have t := Build.Trace.atom op (by simp [op, Named.Op.lower]) safe written
  refine ⟨_, ⟨t.steps,t.frame,t.writes⟩, ?_⟩
  simp [op, Named.Op.lower, eval, Finsupp.update_apply, one, modulus]

theorem entry_exact [NeZero P] (i k : Fin n) (l : Layout W p q n)
    (h : Ready p q z j c s) (t : Tests W i k j s) (col : s 48 = k.val)
    (hc : bits c ≤ 2*P.size+2) (hw : width P.size ≤ W.width) :
    ∃ u a, ExactRun W entry s u a localWrites ∧ a ≤ 12 ∧ u 49 = matrix z j c i k := by
  have room := l.room
  have ctrl : ctl ∈ localWrites := by simp [localWrites]
  have wr : (49 : Fin 256).val ∈ localWrites := by decide
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  by_cases row : i.val = j
  · have no := mt t.row.mp (not_not.mpr row)
    by_cases diag : i = k
    · obtain ⟨u,path,eq⟩ := pivot_diagonal room h.one h.input.modulus hw
      have off := mt t.diag.mp (not_not.mpr diag)
      refine ⟨_,_,branch_off (r := 50) room no t.rowBits ctrl
        (branch_off (r := 51) room off t.diagBits ctrl path), by decide, ?_⟩
      rw [matrix, ite_eq_left row, ite_eq_left diag]
      simp [Finsupp.update_apply, show ctl = 256 from rfl, eq]
    · obtain ⟨u,path,eq⟩ := off_diagonal k l h col hc hw
      refine ⟨_,_,branch_off (r := 50) room no t.rowBits ctrl
        (branch_on (r := 51) room (t.diag.mpr diag) t.diagBits path), by decide, ?_⟩
      simp [Finsupp.update_apply, show ctl = 256 from rfl, matrix, row, diag, eq]
  · have yes := t.row.mpr row
    by_cases diag : i = k
    · have off := mt t.diag.mp (not_not.mpr diag)
      refine ⟨_,_,branch_on (r := 50) room yes t.rowBits
        (branch_off (r := 51) room off t.diagBits ctrl (constant 49 1 room wr w1)), by decide, ?_⟩
      rw [matrix, ite_eq_right row, ite_eq_left diag]
      simp [Finsupp.update_apply, show ctl = 256 from rfl]
    · refine ⟨_,_,branch_on (r := 50) room yes t.rowBits
        (branch_on (r := 51) room (t.diag.mpr diag) t.diagBits
          (constant 49 0 room wr (Nat.zero_le _))), by decide, ?_⟩
      simp [Finsupp.update_apply, matrix, row, diag]

#print axioms entry_exact

end CVPRelease.KernelRAM

