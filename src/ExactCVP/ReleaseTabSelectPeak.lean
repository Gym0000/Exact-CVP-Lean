import ExactCVP.ReleaseTabSelectTransfer

/-! Actual sparse storage and the recorded peak at every prefix. The
incoming memory and incoming peak can be entirely unrelated. -/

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
open LinftySVP.Algorithm renaming space → spaceUsed
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {W : Window} {B : Buffers} {base p n u k r w i j H b : ℕ}
  {P : Program} {a z : State} {E : Finset ℕ}

theorem WordTrace.storage (tr : WordTrace P a j b)
    (writes : WritePrefix P a j E) (cap : ∀ i ∈ E, i ≤ H)
    (le : i ≤ j) (mem : z ∈ (run P i a).support) :
    spaceUsed z.mem ≤ spaceUsed a.mem + E.card * (addressBits H + b + 1) :=
  DenomRAM.space_frame (writes.frame _ le _ mem) cap (tr.changed _ le _ mem)

theorem WordTrace.peak (tr : WordTrace P a j b)
    (writes : WritePrefix P a j E) (cap : ∀ i ∈ E, i ≤ H)
    (le : i ≤ j) (mem : z ∈ (run P i a).support) :
    z.peak ≤ max a.peak (spaceUsed a.mem + E.card * (addressBits H + b + 1)) := by
  induction i generalizing z with
  | zero =>
    obtain rfl : z = a := (PMF.mem_support_pure_iff _ _).mp mem
    exact le_max_left ..
  | succ i ih =>
    have used := tr.storage writes cap le mem
    rw [run_add, PMF.mem_support_bind_iff] at mem
    obtain ⟨v, hv, step⟩ := mem
    rw [run_one] at step
    exact (DenomRAM.step_peak step).trans (max_le (ih (by omega) hv)
      (used.trans (le_max_right ..)))

theorem footprint_limit (hi : 258 ≤ base) (hk : k ≤ u) (hr : r ≤ u) :
    ∀ i ∈ footprint (adjacent base p n u) u n k r, i ≤ top base p n u := by
  rw [adjacent_footprint base p n hk]
  intro i mem
  have := Nat.mul_le_mul_right n hk
  have := Nat.mul_le_mul_right n hr
  unfold top
  simp only [Finset.mem_union, mem_rg] at mem
  rcases mem with ((low | buf) | dense) | out
  · have := regs_low low
    omega
  · omega
  · omega
  · omega

/-- Upper bound on the magnitude length of all changed words, covering
products even when they are overwritten without any subsequent read. -/
def transient (base pc p n u w : ℕ) := 2 * wordLimit base pc p n u w + 1

def extraSpace (base pc p n u w k r : ℕ) :=
  (51 + 3*u + k*n + r*n) * (addrBound base pc p n u + transient base pc p n u w + 1)

theorem extraSpace_le (base pc p n w : ℕ) (hk : k ≤ u) (hr : r ≤ u) :
    extraSpace base pc p n u w k r ≤
      (51 + u*(2*n+3)) * (addrBound base pc p n u + transient base pc p n u w + 1) := by
  apply Nat.mul_le_mul_right
  have := Nat.mul_le_mul_right n hk
  have := Nat.mul_le_mul_right n hr
  rw [Nat.mul_add, Nat.mul_left_comm u 2, Nat.mul_comm u 3]
  omega

/-- At each point the transient word and workspace accounts concern
only changes since entry. Untouched arbitrary data remain charged to a. -/
structure SpaceTrace (P : Program) (a : State) (j base p n u w k r : ℕ) : Prop where
  words : WordTrace P a j (transient base a.pc p n u w)
  sparse : ∀ i ≤ j, ∀ z ∈ (run P i a).support,
    spaceUsed z.mem ≤ spaceUsed a.mem + extraSpace base a.pc p n u w k r ∧
    z.peak ≤ max a.peak (spaceUsed a.mem + extraSpace base a.pc p n u w k r)

theorem WordTrace.spaceTrace (hi : 258 ≤ base) (hk : k ≤ u) (hr : r ≤ u)
    (tr : WordTrace P a j (transient base a.pc p n u w))
    (writes : WritePrefix P a j (footprint (adjacent base p n u) u n k r)) :
    SpaceTrace P a j base p n u w k r := by
  have cap := footprint_limit (p := p) (n := n) hi hk hr
  have addr : addressBits (top base p n u) ≤ addrBound base a.pc p n u :=
    (Nat.size_le_size (le_max_left ..)).trans (address_bound ..)
  refine ⟨tr, fun i le z mem => ?_⟩
  have h := tr.storage writes cap le mem
  have g := tr.peak writes cap le mem
  rw [footprint_card hi hk] at h g
  have field := Nat.add_le_add_right (Nat.add_le_add_right addr (transient base a.pc p n u w)) 1
  have bound := Nat.add_le_add_left (Nat.mul_le_mul_left (51+3*u+k*n+r*n) field) (spaceUsed a.mem)
  exact ⟨h.trans bound, g.trans (max_le_max_left _ bound)⟩

theorem word_limit_sufficient (base pc p n u w : ℕ) :
    ((window (top base p n u) p n u w).env (pc+441)).width ≤ wordLimit base pc p n u w := by
  rw [window_width]
  have le := address_bound base pc p n u
  simp only [wordLimit, wordBound, digits_eq]
  omega

variable {c : Scalars} {X : IntTable p n} {y : Fin p → ℤ} {xs : List (Coeff n)}
    {A : Basis p n} {t : Fin p → ℚ} {qSq : ℚ}

/-- Obtain both the exact instruction-cost sums and the sparse-space
certificate from the placed path, without a well-formedness precondition. -/
theorem resource_trace (hi : 258 ≤ base)
    (h : Input (adjacent base p n xs.length) c X y xs a.mem)
    (rep : Represents c X y A t qSq) (live : a.halted = false) (code : At P a.pc (program a.pc))
    (actual : Edge.ExactRun (sizedWindow base c X y xs) selector a.mem z.mem j
      (footprint (adjacent base p n xs.length) xs.length n (distinct xs).length
        (answer c A t qSq xs).length))
    (law : run P j a = PMF.pure z) (alive : z.halted = false) :
    DenomRAM.Billed P a z j ∧ SpaceTrace P a j base p n xs.length (dataWidth c X y xs)
      (distinct xs).length (answer c A t qSq xs).length := by
  have lay : Allocation (sizedWindow base c X y xs) (adjacent base p n xs.length) p n xs.length :=
    adjacent_layout hi le_rfl
  have trace := word_trace lay h (bounds_data ..) le_rfl rep live code actual
    (word_limit_sufficient base a.pc p n xs.length (dataWidth c X y xs))
  exact ⟨QueryRAM.billed actual clean live code law alive,
    WordTrace.spaceTrace hi (distinct_le xs) (answer_le ..) trace (actual.writes P a rfl live code)⟩

#print axioms transient
#print axioms extraSpace
#print axioms WordTrace.storage
#print axioms WordTrace.peak
#print axioms extraSpace_le
#print axioms resource_trace

end CVPRelease.TabSelect
