import ExactCVP.ReleaseClipRAMAccess

/-! # Bounds for written words, including transient results -/

namespace CVPRelease.ClipRAM

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun)

open Chunks (blockLog indirect)
open Edge (Observed Log loopLog)
open ScoreRAM (Traced)

variable {W : Window} {s y : Memory} {p q r m n u w : ℕ} {e : ℤ}
  {A : Spec.Basis m n} {X : IntTable m n} {z : Spec.Coeff n}
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.Structured (At fragment SameOutside)

variable {P : Program} {x b : State} {H L : ℕ}
open LinftySVP.Algorithm (Instr bits_add_bound bits_sub_bound bits_mul_bound bits_emod_bound
  step run_add)
open LinftySVP.WordRAM.Compiler (InstructionBounds)

def transferFits (w : ℕ) : Option Chunks.Access → Prop
  | none => True
  | some (.read _ a) | some (.write _ a) => bits a ≤ w

theorem update_bound {a : ℕ} {b : ℤ} (hb : bits b ≤ w) (s : Memory) (i : ℕ) :
    s.update a b i = s i ∨ bits (s.update a b i) ≤ w := by
  by_cases eq : i = a
  · subst i; right; simpa
  · left; simp [Finsupp.update_apply, eq]

theorem exec_bound {op : Instr} {pc : ℕ} (h : InstructionBounds H w s op)
    (log : transferFits w (indirect s (some op))) (i : ℕ) :
    (op.exec pc s).2 i = s i ∨ bits ((op.exec pc s).2 i) ≤ 2*w+1 := by
  cases op with
  | const d a =>
    exact update_bound (h.2.trans (by omega)) s i
  | add d a b =>
    exact update_bound ((bits_add_bound _ _ h.2.2.2.1 h.2.2.2.2).trans (by omega)) s i
  | sub d a b =>
    exact update_bound ((bits_sub_bound _ _ h.2.2.2.1 h.2.2.2.2).trans (by omega)) s i
  | mul d a b =>
    have := h.2.2.2
    exact update_bound ((bits_mul_bound (s a) (s b)).trans (by omega)) s i
  | ediv d a b =>
    have div : bits (s a / s b) ≤ bits (s a) := Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)
    exact update_bound ((div.trans h.2.2.2.1).trans (by omega)) s i
  | emod d a b =>
    have := h.2.2.2
    exact update_bound ((bits_emod_bound (s a) (s b)).trans (by omega)) s i
  | load d a =>
    change bits (s (s a).toNat) ≤ w at log
    exact update_bound (log.trans (by omega)) s i
  | store d a =>
    change bits (s a) ≤ w at log
    exact update_bound (log.trans (by omega)) s i
  | jmpPos | randBit | halt => exact Or.inl rfl

theorem step_bound {v : State}
    (h : x.halted = false → ∀ op, P[x.pc]? = some op → InstructionBounds H w x.mem op)
    (log : transferFits w (indirect x.mem P[x.pc]?)) (hv : v ∈ (step P x).support) (i : ℕ) :
    v.mem i = x.mem i ∨ bits (v.mem i) ≤ 2*w+1 := by
  unfold step FasterSVP.RAM.step at hv
  split at hv
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
    exact Or.inl rfl
  · rename_i live
    split at hv
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
      exact Or.inl rfl
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
      exact Or.inl rfl
    · obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
      have hb : bits (if b then (1 : ℤ) else 0) ≤ 1 := by cases b <;> decide
      exact update_bound (hb.trans (by omega)) x.mem i
    · rename_i op _ _ lookup
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
      rw [lookup] at log
      exact exec_bound (h (by simpa using live) op lookup) log i

variable {len k cap j : ℕ} {E : Finset ℕ} {log : Log}

theorem Returned.words_at (ret : Returned W L P x b len k cap E log)
    (vals : ∀ a ∈ log, transferFits (W.env L).width a)
    (hj : j ≤ k) {c : State} (hc : c ∈ (run P j x).support) (i : ℕ) :
    c.mem i = x.mem i ∨ bits (c.mem i) ≤ 2*(W.env L).width+1 := by
  induction j generalizing c with
  | zero =>
    obtain rfl : c = x := (PMF.mem_support_pure_iff _ _).mp hc
    exact Or.inl rfl
  | succ j ih =>
    rw [run_add] at hc
    obtain ⟨a, ha, hc⟩ := (PMF.mem_support_bind_iff _ _ _).mp hc
    rw [LinftySVP.Algorithm.run_one] at hc
    have lt : j < log.length := by rw [ret.length]; exact hj
    have val := vals _ (List.getElem_mem lt)
    rw [← ret.accesses j lt a ha] at val
    rcases step_bound (ret.span.prefix j hj a ha) val hc i with eq | small
    · rw [eq]
      exact ih (Nat.le_of_succ_le hj) ha
    · exact Or.inr small

#print axioms Returned.words_at
#print axioms exec_bound
#print axioms update_bound
#print axioms step_bound

end CVPRelease.ClipRAM
