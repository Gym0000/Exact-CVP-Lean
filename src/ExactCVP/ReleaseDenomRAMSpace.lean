import ExactCVP.ReleaseDenomRAMInterfaces

/-!
# Sparse space at every reachable time

At most l+6 cells can differ from entry. We count an address, a word and
the model's overhead bit for each, without charging all of high memory or
assuming it is zero. The peak theorem permits arbitrary incoming counters.
-/

namespace CVPRelease.DenomRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At fragment SameOutside)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)

variable {P : Program} {x y : State} {W : Window} {m u : Memory}
  {s dst l w : ℕ} {q : Fin l → Pair}

open LinftySVP.Algorithm (space step)
variable {k : ℕ}

def extraSpace (s dst l w : ℕ) : ℕ :=
  (l+6) * (addrLen (max (s+2*l) (dst+l)) + tempBits s dst l w + 1)

theorem space_frame {E : Finset ℕ} {hi b : ℕ} (fr : SameOutside E m u)
    (cap : ∀ a ∈ E, a ≤ hi) (words : ∀ a, u a = m a ∨ bits (u a) ≤ b) :
    space u ≤ space m + E.card * (addressBits hi + b + 1) := by
  let same := u.support.filter (fun a => u a = m a)
  let changed := u.support.filter (fun a => ¬ u a = m a)
  have old : same ⊆ m.support := by
    intro a ha
    obtain ⟨ha, eq⟩ := Finset.mem_filter.mp ha
    rw [Finsupp.mem_support_iff, ← eq]
    exact Finsupp.mem_support_iff.mp ha
  have fresh : changed ⊆ E := by
    intro a ha
    by_contra h
    exact (Finset.mem_filter.mp ha).2 (fr a h)
  change (∑ a ∈ u.support, (addressBits a + bits (u a) + 1)) ≤
    (∑ a ∈ m.support, (addressBits a + bits (m a) + 1)) + _
  rw [← Finset.sum_filter_add_sum_filter_not u.support (fun a => u a = m a)]
  apply Nat.add_le_add
  · exact (Finset.sum_congr (s₂ := same) rfl (fun a ha => by
      rw [(Finset.mem_filter.mp ha).2])).trans_le (Finset.sum_le_sum_of_subset old)
  · calc
      _ ≤ ∑ _a ∈ changed, (addressBits hi + b + 1) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have w := (words a).resolve_left (Finset.mem_filter.mp ha).2
        have h : addressBits a ≤ addressBits hi := Nat.size_le_size (cap _ (fresh ha))
        omega
      _ ≤ _ := by
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Finset.card_le_card fresh)

theorem step_peak {v : State} (hv : v ∈ (step P x).support) :
    v.peak ≤ max x.peak (space v.mem) := by
  unfold step FasterSVP.RAM.step at hv
  split at hv
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
    exact le_max_left ..
  · split at hv
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
      exact le_max_left ..
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
      exact le_rfl
    · obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
      exact le_rfl
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
      exact le_rfl

namespace Completed

variable (h : Completed W P x y s dst w q)
include h

theorem space_at (hk : k ≤ ticks l) {v : State} (hv : v ∈ (run P k x).support) :
    space v.mem ≤ space x.mem + extraSpace s dst l w := by
  obtain ⟨_, cut⟩ := h.cut
  have low := cut.layout.dstLow
  have cap : ∀ a ∈ writes dst l, a ≤ max (s+2*l) (dst+l) := by
    intro a ha
    rw [mem_writes] at ha
    omega
  have fr := (h.frames k hk v hv).mono footprint_subset
  rw [extraSpace, addrLen_eq, ← writes_card (l := l) low]
  exact space_frame fr cap (h.temps k hk v hv)

theorem peak_at (hk : k ≤ ticks l) {v : State} (hv : v ∈ (run P k x).support) :
    v.peak ≤ max x.peak (space x.mem + extraSpace s dst l w) := by
  induction k generalizing v with
  | zero =>
    obtain rfl : v = x := (PMF.mem_support_pure_iff _ _).mp hv
    exact le_max_left ..
  | succ k ih =>
    have sp := h.space_at hk hv
    rw [run_add] at hv
    obtain ⟨a, ha, hv⟩ := (PMF.mem_support_bind_iff _ _ _).mp hv
    rw [LinftySVP.Algorithm.run_one] at hv
    exact (step_peak hv).trans (max_le (ih (Nat.le_of_succ_le hk) ha)
      (sp.trans (le_max_right ..)))

theorem sparse_peak : y.peak ≤ max x.peak (space x.mem + extraSpace s dst l w) :=
  h.peak_at le_rfl h.toPlaced.member

end Completed

/-- A family of inputs witnessing linear growth in the product of count
and width. Every denominator is 2^w and every numerator is one. -/
def powers (l w : ℕ) : Fin l → Pair := fun _ => ⟨1,2^w,by positivity⟩

theorem powers_fit (l w : ℕ) : Fits (w+1) (powers l w) := by
  intro i
  change (1 : ℕ).size ≤ w+1 ∧ (2^w : ℕ).size ≤ w+1
  rw [Nat.size_pow, show (1 : ℕ).size = 1 by decide +kernel]
  omega

theorem powers_bits (l w : ℕ) : bits (product (powers l w) : ℤ) = l*w+1 := by
  rw [product_eq]
  change (∏ _i : Fin l, 2^w : ℕ).size = _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.size_pow, Nat.mul_comm]

theorem width_witness (lay : Layout W s dst l) (input : Ready s dst (powers l w) m)
    (width : l*(w+1) ≤ W.width) :
    Runs W denomText m (ticks l) (footprint dst l) (fun u =>
      Written s dst (powers l w) u ∧ bits (u 220) = l*w+1) := by
  apply (kernel_run lay input (powers_fit l w) width).result
  exact fun _ _ h => ⟨h, by rw [h.result, powers_bits]⟩

#print axioms extraSpace
#print axioms Completed.peak_at
#print axioms width_witness

end CVPRelease.DenomRAM
