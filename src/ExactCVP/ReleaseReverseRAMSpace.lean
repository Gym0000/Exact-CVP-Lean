import ExactCVP.ReleaseReverseRAMWords

/-! # Sparse space charged only for the writable bank and prefix -/

namespace CVPRelease.ReverseRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open ScalarBounds (tapeBound ratBits)
open IntegerReverse (program before tapeBits)

open LinftySVP.Algorithm (init step_deterministic deterministicState run_add run_halted)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open GaussRAM (relocate Aligned PriceTrace)
open CenterRAM (image image_at relocated relocate_load consumed)

open LinftySVP.Algorithm (space_update_le)

theorem bank_card : bankWrites.card = 49 := by
  have eq : bankWrites = rg 20 12 ∪ {33, 36, 37, 40, 47, 48} ∪ rg 200 4 ∪
      rg 210 3 ∪ rg 220 6 ∪ rg 230 7 ∪ rg 240 8 ∪ {249, 251, 256} := by
    ext j
    simp only [bankWrites, CenterRAM.callWrites, Finset.mem_union, CenterRAM.mem_writes,
      ScalarLoop.mem_writes, mem_rg, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [eq]
  decide

theorem writes_card {vec : ℕ} (high : 256 < vec) (k : ℕ) : (writes vec k).card = 49+k := by
  have disj : Disjoint bankWrites (rg vec k) := by
    apply Finset.disjoint_left.mpr
    intro j hb hj
    have := bank_bound hb
    rw [mem_rg] at hj
    omega
  rw [writes, Finset.card_union_of_disjoint disj, bank_card]
  simp [rg]

private theorem space_delta {m v : Memory} {A B : ℕ} (E : Finset ℕ)
    (small : ∀ a, v a = m a ∨ a ∈ E ∧ addressBits a ≤ A ∧ bits (v a) ≤ B) :
    space v ≤ space m + E.card * (A+B+1) := by
  induction E using Finset.induction_on generalizing v with
  | empty =>
    have eq : v = m := by ext a; simpa using small a
    simp [eq]
  | @insert a E ha ih =>
    have less : space (v.update a (m a)) ≤ space m + E.card * (A+B+1) := by
      apply ih
      intro i
      by_cases eq : i = a
      · simp [eq]
      simpa [Finsupp.update_apply, eq] using small i
    rw [Finset.card_insert_of_notMem ha, Nat.succ_mul]
    rcases small a with same | ⟨_, addr, word⟩
    · rw [← same, Finsupp.update_self] at less
      omega
    · have add := space_update_le (v.update a (m a)) a (v a)
      rw [Finsupp.update_idem, Finsupp.update_self] at add
      omega

/-- At most 49 bank/control cells and k vector words can increase space.
Each pays the address bits, magnitude bits and a sign bit. -/
def extraSpace (k A d : ℕ) := (49+k)*(A+(2*d+1)+1)

variable {P : Program} {s z : State} {k fuel vec cells d : ℕ}
  {states : ℕ → State} {ops : ℕ → Instr}

theorem prefix_space (high : 256 < vec) (top : vec+k ≤ cells)
    (tr : PriceTrace P s z fuel states ops) (data : LocalPrefix P s.pc s fuel cells d)
    (exitPc : z.pc = s.pc+383) (wr : WritePrefix P s fuel (writes vec k))
    (j : ℕ) (hj : j ≤ fuel) :
    space (states j).mem ≤ space s.mem + extraSpace k (addressBits cells) d := by
  unfold extraSpace
  rw [← writes_card high k]
  apply space_delta
  intro a
  by_cases hit : a ∈ writes vec k
  · rcases prefix_words tr data exitPc j hj a with small | same
    · refine .inr ⟨hit, Nat.size_le_size ?_, small⟩
      rw [writes, Finset.mem_union, mem_rg] at hit
      rcases hit with h | h
      · have := bank_bound h
        omega
      · omega
    · exact .inl same.1
  · exact .inl (wr.frame j hj _ (tr.support hj) a hit)

theorem peak_bound (high : 256 < vec) (top : vec+k ≤ cells)
    (tr : PriceTrace P s z fuel states ops) (data : LocalPrefix P s.pc s fuel cells d)
    (exitPc : z.pc = s.pc+383) (wr : WritePrefix P s fuel (writes vec k))
    (j : ℕ) (hj : j ≤ fuel) :
    (states j).peak ≤ max s.peak (space s.mem + extraSpace k (addressBits cells) d) := by
  induction j with
  | zero => rw [tr.start]; exact le_max_left ..
  | succ j ih =>
    have current := prefix_space high top tr data exitPc wr (j+1) hj
    rw [tr.next j hj] at current ⊢
    exact max_le (ih (by omega)) (current.trans (le_max_right ..))

#print axioms extraSpace
#print axioms bank_card
#print axioms peak_bound

end CVPRelease.ReverseRAM
