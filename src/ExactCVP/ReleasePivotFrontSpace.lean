import ExactCVP.ReleasePivotFrontBill

/-! # Operand widths, written words and peak space including the caller -/

namespace CVPRelease.PivotFront

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming State → RamState, Program → Prog, run → ramRun,
  Memory → Mem, bits → ramBits
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm (deterministicState instructionCost)
open LinftySVP.Algorithm renaming Instr → RamInstr

open LinftySVP.Algorithm (bits_add_bound bits_sub_bound bits_mul_bound bits_emod_bound)
open LinftySVP.Algorithm renaming space → ramSpace

/-- The actual price pays for both words of an indirect operation,
including the value being loaded or stored. -/
theorem operands_paid (m : Mem) (op : RamInstr) :
    ∀ a ∈ operands m op, ramBits a ≤ instructionCost m op := by
  cases op <;> simp [operands,ramBits,LinftySVP.Algorithm.instructionCost,FasterSVP.RAM.Instr.cost,
    Nat.mul_add,Nat.add_mul] <;> omega

/-- Any newly written word fits the charge for this instruction. -/
theorem write_paid (m : Mem) (pc a : ℕ) (op : RamInstr) :
    (op.exec pc m).2 a = m a ∨ ramBits ((op.exec pc m).2 a) ≤ instructionCost m op := by
  cases op <;> simp only [FasterSVP.RAM.Instr.exec,Finsupp.update_apply,LinftySVP.Algorithm.instructionCost,
    FasterSVP.RAM.Instr.cost]
  all_goals first | (left; trivial) | (split <;> first | (left; trivial) | right)
  case add.isTrue d x y _ =>
    have := bits_add_bound (m x) (m y) (Nat.le_add_right ..) (Nat.le_add_left ..)
    dsimp only [ramBits] at *; omega
  case sub.isTrue d x y _ =>
    have := bits_sub_bound (m x) (m y) (Nat.le_add_right ..) (Nat.le_add_left ..)
    dsimp only [ramBits] at *; omega
  case mul.isTrue d x y _ =>
    have := bits_mul_bound (m x) (m y)
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
    dsimp only [ramBits] at *; omega
  case ediv.isTrue d x y _ =>
    have div : ramBits (m x / m y) ≤ ramBits (m x) :=
      Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
    dsimp only [ramBits] at *; omega
  case emod.isTrue d x y _ =>
    have := bits_emod_bound (m x) (m y)
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
    dsimp only [ramBits] at *; omega
  all_goals dsimp only [ramBits] at *; omega

variable {F src n w : ℕ} {i : Fin n} {z : Fin (n-i.val) → ℤ}
    {P : Prog} {s x y u : RamState} {k j : ℕ} {h : Entry F src w i z s.mem}

namespace Placed

variable (run : Placed (s := s) h P x y u k j) {d : ℕ} {v : RamState}
include run

/-- This bound also applies to a predecessor with a peak smaller than
its current sparse space. A large incoming peak is retained by a maximum. -/
theorem growth (le : d ≤ 7+(k+j)) (hv : v ∈ (ramRun P d s).support) :
    ramSpace v.mem ≤ ramSpace s.mem + 2*(v.time-s.time) ∧
    v.peak ≤ max s.peak (ramSpace s.mem + 2*(v.time-s.time)) ∧
    (0 < d → LinftySVP.Algorithm.WellFormed v) ∧
    ∀ a, v.mem a = s.mem a ∨ ramBits (v.mem a) ≤ v.time-s.time := by
  induction d generalizing v with
  | zero =>
    obtain rfl : v = s := (PMF.mem_support_pure_iff ..).mp hv
    exact ⟨Nat.le_add_right ..,le_max_left ..,by omega,fun _ => Or.inl rfl⟩
  | succ d ih =>
    rw [LinftySVP.Algorithm.run_add] at hv
    obtain ⟨a,ha,hv⟩ := (PMF.mem_support_bind_iff ..).mp hv
    obtain ⟨space,peak,_,words⟩ := ih (Nat.le_of_succ_le le) ha
    obtain ⟨op,_,_,one⟩ := run.fetch le ha
    rw [one,PMF.mem_support_pure_iff] at hv
    subst v
    have old := (FasterSVP.RAM.run_mono _ _ _ _ ha).1
    have delta : (deterministicState a op).time - s.time =
        a.time - s.time + instructionCost a.mem op := by
      change a.time + instructionCost a.mem op - s.time = _
      omega
    rw [delta]
    have grow := LinftySVP.Algorithm.exec_space_growth op a.mem a.pc
    have bound : ramSpace (op.exec a.pc a.mem).2 ≤
        ramSpace s.mem + 2*(a.time-s.time+instructionCost a.mem op) := by omega
    refine ⟨bound,max_le ?_ (bound.trans (le_max_right ..)),fun _ => le_max_right ..,?_⟩
    · exact peak.trans (max_le_max le_rfl (by omega))
    · intro b
      rcases write_paid a.mem a.pc b op with eq | small
      · change (op.exec a.pc a.mem).2 b = _ ∨ ramBits ((op.exec a.pc a.mem).2 b) ≤ _
        rw [eq]
        exact (words b).imp_right fun hw => hw.trans (Nat.le_add_right ..)
      · exact Or.inr (small.trans (Nat.le_add_left ..))

theorem peak : u.peak ≤ max s.peak (ramSpace s.mem + 2*fee F n w s.pc) ∧
    LinftySVP.Algorithm.WellFormed u := by
  have mem : u ∈ (ramRun P (7+(k+j)) s).support := by rw [run.whole.actual]; simp
  obtain ⟨_,upper,well,_⟩ := run.growth le_rfl mem
  have time := run.time_bound
  exact ⟨upper.trans (max_le_max le_rfl (by omega)),well (by omega)⟩

theorem words (le : d ≤ 7+(k+j)) (hv : v ∈ (ramRun P d s).support) (a : ℕ) :
    v.mem a = s.mem a ∨ ramBits (v.mem a) ≤ fee F n w s.pc := by
  have time := (run.during le hv).2.2.2.1.trans run.time_bound
  exact ((run.growth le hv).2.2.2 a).imp_right (fun bound => bound.trans (by omega))

theorem operands_bound : AtSteps P (7+(k+j)) s (fun m op =>
    ∀ a ∈ operands m op, ramBits a ≤ fee F n w s.pc) := by
  intro d early v mem _ op found a hit
  obtain ⟨instr,eq,_,one⟩ := run.fetch early mem
  obtain rfl := Option.some.inj (eq.symm.trans found)
  have next : deterministicState v instr ∈ (ramRun P (d+1) s).support := by
    rw [LinftySVP.Algorithm.run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨v,mem,by rw [one]; simp⟩
  have t := (run.during early next).2.2.2.1.trans run.time_bound
  change v.time + instructionCost v.mem instr ≤ _ at t
  have old := (FasterSVP.RAM.run_mono _ _ _ _ mem).1
  exact (operands_paid _ _ a hit).trans (by omega)

end Placed

#print axioms operands_paid
#print axioms write_paid
#print axioms Placed.growth
#print axioms Placed.peak
#print axioms Placed.words
#print axioms Placed.operands_bound

end CVPRelease.PivotFront
