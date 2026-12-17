import ExactCVP.ReleaseTabSelectPrice

/-!
A comparison execution bounds every transferred value, including indirect
loads and branch tests. In the comparison memory, replace each oversized
initial word by a value wider than the entire running-time bound. The
uniform dirty-memory theorem applies there too. No executed instruction
can afford to read such a word. This is a proof about the given program,
with no initialization code or comparison machine in the selector.
-/

namespace CVPRelease.TabSelect

open LinftySVP.Algorithm (Memory Program State run addressBits bits bits_mul_bound)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable TableAt RowAt)
open TableRows (distinct select score margin)
open LinftySVP.Algorithm (Instr step run_one run_add deterministicState instructionCost space
  bits_add_bound bits_sub_bound bits_emod_bound step_deterministic)
open LinftySVP.WordRAM.Compiler (InstructionBounds)

namespace Transfer

/-- Only a proof witness. The actual entry can have any sparse contents. -/
noncomputable def comparison (d T : ℕ) (m : Memory) : Memory :=
  Finsupp.mapRange (fun x => if bits x ≤ 2*d+1 then x else ((2^T : ℕ) : ℤ))
    (ite_eq_left (show bits (0 : ℤ) ≤ 2*d+1 from Nat.zero_le _)) m

variable {s m b : Memory} {d T a cells : ℕ}

theorem comparison_eq (small : bits (s a) ≤ 2*d+1) : comparison d T s a = s a := by
  rw [comparison, Finsupp.mapRange_apply, ite_eq_left small]

/-- Every cell either agrees at a small value or still has its own
original value and is unaffordable in the comparison execution. -/
def Related (s m b : Memory) (d T : ℕ) : Prop :=
  ∀ i, (m i = b i ∧ bits (m i) ≤ 2*d+1) ∨ (m i = s i ∧ T < bits (b i))

theorem start (s : Memory) (d T : ℕ) : Related s s (comparison d T s) d T := by
  intro i
  by_cases h : bits (s i) ≤ 2*d+1
  · exact .inl ⟨(comparison_eq h).symm, h⟩
  · refine .inr ⟨rfl, ?_⟩
    rw [comparison, Finsupp.mapRange_apply, ite_eq_right h, Setup.bits_nat, Nat.size_pow]
    exact Nat.lt_succ_self _

theorem Related.read (rel : Related s m b d T) (i : ℕ) (cost : bits (b i) ≤ T) :
    m i = b i ∧ bits (b i) ≤ 2*d+1 := by
  obtain ⟨eq, le⟩ := (rel i).resolve_right (fun h => cost.not_gt h.2)
  exact ⟨eq, eq ▸ le⟩

theorem Related.write (rel : Related s m b d T) (i : ℕ) (x : ℤ)
    (small : bits x ≤ 2*d+1) : Related s (m.update i x) (b.update i x) d T := by
  intro j
  by_cases eq : j = i
  · exact .inl (by simp [eq, small])
  · simpa only [Finsupp.update_apply, ite_eq_right eq] using rel j

theorem step_operands {op : Instr} (cost : instructionCost b op ≤ T) :
    ∀ z ∈ operands b op, bits z ≤ T := by
  cases op <;> simp only [instructionCost, FasterSVP.RAM.Instr.cost, bits, operands,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at cost ⊢
  all_goals first | omega | (rw [Nat.add_mul, Nat.mul_add, one_mul, mul_one] at cost; omega)

theorem Related.exec (rel : Related s m b d T) (pc : ℕ) (op : Instr)
    (ib : InstructionBounds cells d b op) (cost : instructionCost b op ≤ T) :
    (op.exec pc m).1 = (op.exec pc b).1 ∧
    Related s (op.exec pc m).2 (op.exec pc b).2 d T ∧
    ∀ z ∈ operands m op, bits z ≤ 2*d+1 := by
  have rd (i : ℕ) (mem : b i ∈ operands b op) := rel.read i (step_operands cost _ mem)
  cases op with
  | const i z =>
    have le := ib.2.trans (show d ≤ 2*d+1 by omega)
    exact ⟨rfl, rel.write i z le, by simp [operands, le]⟩
  | add i j k | sub i j k | mul i j k | ediv i j k | emod i j k =>
    obtain ⟨x, wx⟩ := rd j (by simp [operands])
    obtain ⟨y, wy⟩ := rd k (by simp [operands])
    have hx := ib.2.2.2.1
    have hy := ib.2.2.2.2
    refine ⟨rfl, ?_, by simp [operands, x, y, wx, wy]⟩
    simp only [FasterSVP.RAM.Instr.exec, x, y]
    apply rel.write
    first
    | exact (bits_add_bound _ _ hx hy).trans (by omega)
    | exact (bits_sub_bound _ _ hx hy).trans (by omega)
    | exact (bits_mul_bound _ _).trans (by omega)
    | exact (show bits (b j / b k) ≤ bits (b j) from
        Nat.size_le_size (Int.natAbs_ediv_le_natAbs ..)).trans (by omega)
    | exact (bits_emod_bound _ _).trans (by omega)
  | load i j =>
    obtain ⟨x, wx⟩ := rd j (by simp [operands])
    obtain ⟨v, wv⟩ := rd (b j).toNat (by simp [operands])
    refine ⟨rfl, ?_, by simp [operands, x, v, wx, wv]⟩
    simp only [FasterSVP.RAM.Instr.exec, x, v]
    exact rel.write i _ wv
  | store i j =>
    obtain ⟨x, wx⟩ := rd i (by simp [operands])
    obtain ⟨v, wv⟩ := rd j (by simp [operands])
    refine ⟨rfl, ?_, by simp [operands, x, v, wx, wv]⟩
    simp only [FasterSVP.RAM.Instr.exec, x, v]
    exact rel.write _ _ wv
  | jmpPos i target =>
    obtain ⟨x, wx⟩ := rd i (by simp [operands])
    exact ⟨by simp [FasterSVP.RAM.Instr.exec, x], rel, by simp [operands, x, wx]⟩
  | randBit | halt => exact ⟨rfl, rel, by simp [operands]⟩

#print axioms start
#print axioms Related.exec

end Transfer
end CVPRelease.TabSelect
