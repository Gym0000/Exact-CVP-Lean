import ExactCVP.ReleaseVarianceRAMTrace

/-! # Transient word sizes and sparse space on dirty memory -/

namespace CVPRelease.VarianceRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits tapeBound)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Algorithm (init step_deterministic deterministicState run_add run_halted)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open GaussRAM (relocate Aligned PriceTrace)
open CenterRAM (image image_at relocated uses)

open LinftySVP.Algorithm (bits_add_bound bits_sub_bound space_update_le)

variable {P : Program} {s z : State} {i : Instr} {m : Memory}
  {pc base fuel cells d L k dst : ℕ} {states : ℕ → State} {ops : ℕ → Instr}

private theorem step_word (ok : valid i = true) (b : InstructionBounds cells d m i)
    (value : ∀ r, transferReg i = some r → bits ((i.exec pc m).2 r) ≤ d) (a : ℕ) :
    (i.exec pc m).2 a = m a ∨ bits ((i.exec pc m).2 a) ≤ 2*d+1 := by
  have put (r : ℕ) (v : ℤ) (hv : bits v ≤ 2*d+1) :
      (m.update r v) a = m a ∨ bits ((m.update r v) a) ≤ 2*d+1 := by
    by_cases e : a = r
    · right
      simpa [e] using hv
    · left
      simp [Finsupp.update_apply, e]
  cases i with
  | const r v => exact put r v (b.2.trans (by omega))
  | add r l t => exact put r _ ((bits_add_bound _ _ b.2.2.2.1 b.2.2.2.2).trans (by omega))
  | sub r l t => exact put r _ ((bits_sub_bound _ _ b.2.2.2.1 b.2.2.2.2).trans (by omega))
  | mul r l t => exact put r _ ((AtanLoop.product_bits b.2.2.2.1 b.2.2.2.2).trans (by omega))
  | ediv r l t =>
    have h : bits (m l / m t) ≤ bits (m l) := Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)
    exact put r _ ((h.trans b.2.2.2.1).trans (by omega))
  | emod r l t =>
    apply put r (m l % m t)
    by_cases hz : m t = 0
    · rw [hz, Int.emod_zero]
      exact b.2.2.2.1.trans (by omega)
    have := Int.emod_nonneg (m l) hz
    have := Int.emod_lt (m l) hz
    have le : (m l % m t).natAbs ≤ (m t).natAbs := by omega
    exact (Nat.size_le_size le).trans (b.2.2.2.2.trans (by omega))
  | load r p =>
    by_cases eq : a = r
    · subst a
      exact .inr ((value r rfl).trans (by omega))
    · left
      change (m.update r _) a = _
      simp [Finsupp.update_apply, eq]
  | store p r =>
    have wd := value r rfl
    change bits ((m.update (m p).toNat (m r)) r) ≤ d at wd
    simp [Finsupp.update_apply] at wd
    exact put (m p).toNat (m r) (wd.trans (by omega))
  | jmpPos => exact Or.inl rfl
  | _ => cases ok

/-- Every changed word is small, even between the two stores of a pair. -/
theorem prefix_words (tr : PriceTrace P s z fuel states ops)
    (h : LocalPrefix P base L s fuel cells d) (done : z.pc = L)
    (j : ℕ) (hj : j ≤ fuel) (a : ℕ) :
    (states j).mem a = s.mem a ∨ bits ((states j).mem a) ≤ 2*d+1 := by
  induction j with
  | zero => rw [tr.start]; exact Or.inl rfl
  | succ j ih =>
    obtain ⟨_, _, _, op, fetch, ok, bound, next⟩ := h j hj _ (tr.support (by omega))
    have move := tr.next j hj
    rw [← Option.some.inj (fetch.symm.trans (tr.fetch j hj))] at move
    have mem : (states (j+1)).mem = (op.exec (states j).pc (states j).mem).2 := by
      rw [move]
      rfl
    have val (r : ℕ) (e : transferReg op = some r) :
        bits ((op.exec (states j).pc (states j).mem).2 r) ≤ d := by
      obtain ⟨lim, use, read, useReg⟩ := next r e
      have n : (states (j+1)).pc = (states j).pc+1 := by
        rw [move]
        cases op <;> first | rfl | cases e
      have later : j+1 < fuel := by
        refine lt_of_le_of_ne hj fun eq => ?_
        rw [eq, tr.finish, done] at n
        omega
      rw [← n] at read
      rw [← mem]
      exact CenterRAM.uses_bits useReg
        (h.bounds _ later _ (tr.support hj) (h _ later _ (tr.support hj)).1 _ read)
    rw [mem]
    rcases step_word ok bound val a with same | small
    · rw [same]
      exact ih (by omega)
    · exact Or.inr small

theorem writes_card (high : 256 < dst) (k : ℕ) : (writes dst k).card = 186+2*k := by
  have eq : writes dst k = (temps ∪ {210, 211, 212, 213, 254}) ∪ rg dst (2*k) := by
    ext i
    simp only [mem_writes, Finset.mem_union, mem_rg, mem_temps, Finset.mem_insert,
      Finset.mem_singleton]
    omega
  have apart : Disjoint (temps ∪ {210, 211, 212, 213, 254}) (rg dst (2*k)) := by
    apply Finset.disjoint_left.mpr
    simp only [Finset.mem_union, mem_rg, mem_temps, Finset.mem_insert, Finset.mem_singleton]
    intros
    omega
  have size : (temps ∪ {210, 211, 212, 213, 254}).card = 186 := by
    have dis : Disjoint temps {210, 211, 212, 213, 254} := by
      apply Finset.disjoint_left.mpr
      simp only [mem_temps, Finset.mem_insert, Finset.mem_singleton]
      intros
      omega
    rw [Finset.card_union_of_disjoint dis]
    have count : temps.card = 181 := by
      rw [temps, Finset.card_union_of_disjoint (by simp)]
      simp
    rw [count]
    decide
  rw [eq, Finset.card_union_of_disjoint apart, size]
  simp [rg]

private theorem space_le {v : Memory} {A B : ℕ} (E : Finset ℕ)
    (h : ∀ i, v i = m i ∨ i ∈ E ∧ addressBits i ≤ A ∧ bits (v i) ≤ B) :
    space v ≤ space m + E.card * (A+B+1) := by
  induction E using Finset.induction_on generalizing v with
  | empty =>
    have eq : v = m := by ext a; simpa using h a
    simp [eq]
  | @insert i E hi ih =>
    have smaller : space (v.update i (m i)) ≤ space m + E.card * (A+B+1) := by
      apply ih
      intro j
      by_cases eq : j = i
      · simp [eq]
      simpa [Finsupp.update_apply, eq] using h j
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
    rcases h i with same | ⟨_, addr, word⟩
    · rw [← same, Finsupp.update_self] at smaller
      omega
    · have add := space_update_le (v.update i (m i)) i (v i)
      rw [Finsupp.update_idem, Finsupp.update_self] at add
      omega

def extraSpace (k A d : ℕ) := (186+2*k)*(A+(2*d+1)+1)

theorem prefix_space (high : 256 < dst) (top : dst+2*k ≤ cells)
    (tr : PriceTrace P s z fuel states ops) (h : LocalPrefix P base L s fuel cells d)
    (done : z.pc = L) (wr : WritePrefix P s fuel (writes dst k)) (j : ℕ) (hj : j ≤ fuel) :
    space (states j).mem ≤ space s.mem + extraSpace k (addressBits cells) d := by
  unfold extraSpace
  rw [← writes_card high k]
  apply space_le
  intro a
  by_cases hit : a ∈ writes dst k
  · rcases prefix_words tr h done j hj a with same | small
    · exact .inl same
    · refine .inr ⟨hit, Nat.size_le_size ?_, small⟩
      rw [mem_writes] at hit
      omega
  · exact .inl (wr.frame j hj _ (tr.support hj) a hit)

theorem prefix_peak (high : 256 < dst) (top : dst+2*k ≤ cells)
    (tr : PriceTrace P s z fuel states ops) (h : LocalPrefix P base L s fuel cells d)
    (done : z.pc = L) (wr : WritePrefix P s fuel (writes dst k)) (j : ℕ) (hj : j ≤ fuel) :
    (states j).peak ≤ max s.peak (space s.mem + extraSpace k (addressBits cells) d) := by
  induction j with
  | zero => rw [tr.start]; exact le_max_left ..
  | succ j ih =>
    have here := prefix_space high top tr h done wr (j+1) hj
    rw [tr.next j hj] at here ⊢
    exact max_le (ih (by omega)) (here.trans (le_max_right ..))

#print axioms extraSpace
#print axioms prefix_words
#print axioms prefix_space
#print axioms prefix_peak

end CVPRelease.VarianceRAM
