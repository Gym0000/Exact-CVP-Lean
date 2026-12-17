import ExactCVP.ReleaseKernelRAMRun

/-!
# Relating arbitrary initial words to actual reads

The bit cost of a read dominates the size of its operand, including a load
through a pointer. Until a cell is first read or written, changing its initial
word can change sparse space, but leaves control and the other words alone.
-/

namespace CVPRelease.KernelRAM

open LinftySVP.Algorithm (Memory bits Program State run step Instr instructionCost
  run_add run_one run_support_extend)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)

variable {B : Program} {t v w y : State} {a j k : ℕ} {i : Instr}

/-- Direct read addresses and the effective data address for loads. -/
def readCells (m : Memory) : Instr → List ℕ
  | .add _ x y | .sub _ x y | .mul _ x y | .ediv _ x y | .emod _ x y
  | .store x y => [x,y]
  | .load _ x => [x,(m x).toNat]
  | .jmpPos x _ => [x]
  | _ => []

theorem read_cost {m : Memory} (h : a ∈ readCells m i) :
    bits (m a) ≤ instructionCost m i := by
  have product (x y : ℕ) : x+y ≤ (x+1)*(y+1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  cases i <;> simp [readCells] at h <;> simp only [instructionCost, FasterSVP.RAM.Instr.cost]
  all_goals
    first | subst a | rcases h with rfl | rfl
  all_goals
    unfold bits
    first | omega | exact (by
      refine le_trans ?_ (Nat.le_add_left _ _)
      apply le_trans _ (product _ _)
      omega)

theorem read_or_write {m : Memory} (h : a ∈ memoryAddresses m i) :
    a ∈ readCells m i ∨ writeTarget m i = some a := by
  cases i <;> simp [memoryAddresses, readCells, writeTarget] at h ⊢ <;> grind

theorem step_charge (live : t.halted = false) (fetch : B[t.pc]? = some i)
    (hv : v ∈ (step B t).support) : v.time = t.time + instructionCost t.mem i := by
  cases i <;> simp only [step, FasterSVP.RAM.step, live, Bool.false_eq_true, ite_false, fetch] at hv
  all_goals
    first
    | obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
      rfl
    | obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
      rfl

theorem elapsed (hv : v ∈ (run B k t).support) : t.time ≤ v.time := by
  induction k generalizing v with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
    exact le_rfl
  | succ k ih =>
    rw [run_add] at hv
    obtain ⟨u,hu,hv⟩ := (PMF.mem_support_bind_iff _ _ _).mp hv
    rw [run_one] at hv
    apply (ih hu).trans
    cases live : u.halted with
    | true =>
      rw [LinftySVP.Algorithm.step_halted _ _ live, PMF.mem_support_pure_iff] at hv
      exact hv.symm ▸ le_rfl
    | false =>
      cases fetch : B[u.pc]? with
      | none =>
        simp only [step, FasterSVP.RAM.step, live, Bool.false_eq_true, ite_false, fetch,
          PMF.mem_support_pure_iff] at hv
        subst v
        exact le_rfl
      | some op =>
        rw [step_charge live fetch hv]
        exact Nat.le_add_right ..

theorem operand_le_finish {last : State} (path : run B k t = PMF.pure last)
    (hj : j < k) (hv : v ∈ (run B j t).support) (live : v.halted = false)
    (fetch : B[v.pc]? = some i) (read : a ∈ readCells v.mem i) :
    bits (v.mem a) ≤ last.time := by
  obtain ⟨u,hu⟩ := (step B v).support_nonempty
  have mid : u ∈ (run B (j+1) t).support := by
    rw [run_add, PMF.mem_support_bind_iff]
    exact ⟨v,hv,by rw [run_one]; exact hu⟩
  obtain ⟨r, hr, tail⟩ := run_support_extend B t u hj mid
  rw [path, PMF.mem_support_pure_iff] at hr
  subst r
  apply (read_cost read).trans
  apply le_trans _ (elapsed tail)
  rw [step_charge live fetch hu]
  exact Nat.le_add_left ..

/-- Two states at the same control point with one word replaced. -/
structure Diff (a : ℕ) (x : ℤ) (v w : State) : Prop where
  pc : w.pc = v.pc
  halted : w.halted = v.halted
  mem : w.mem = v.mem.update a x

theorem Diff.step {x : ℤ} (d : Diff a x t w) (live : t.halted = false)
    (fetch : B[t.pc]? = some i) (nr : a ∉ readCells t.mem i) (nw : writeTarget t.mem i ≠ some a)
    (hv : v ∈ (step B t).support) :
    ∃ y ∈ (step B w).support, Diff a x v y := by
  cases i <;>
    simp only [step, FasterSVP.RAM.step, d.pc, d.halted, live, Bool.false_eq_true, ite_false, fetch]
      at hv ⊢
  all_goals
    first
    | obtain ⟨bit,hb,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
      refine ⟨_, (PMF.mem_support_map_iff _ _ _).mpr ⟨bit,hb,rfl⟩, ?_⟩
    | obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
      refine ⟨_, (PMF.mem_support_pure_iff _ _).mpr rfl, ?_⟩
  all_goals
    simp [writeTarget, readCells] at nr nw
    constructor <;> simp only [FasterSVP.RAM.State.advance, FasterSVP.RAM.Instr.exec, d.mem]
  all_goals
    try simp (disch := grind) only [Finsupp.update_apply, ite_eq_right]
  all_goals exact Finsupp.update_comm _ (by grind) _ _

end CVPRelease.KernelRAM

