import ExactCVP.ReleaseWinnerRAMCharge

namespace CVPRelease.WinnerRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount,
  addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

variable {W : Window} {B : Bases} {u K w k n a : ℕ}
variable {key : Fin u → ℕ} {score : Fin u → ℤ} {i : Fin u}
variable {m v z : Mem}

/-! # The sparse RAM does not allocate K cells by clearing all the stamps -/

open LinftySVP.Algorithm renaming space → ramSpace, step → cpuStep

theorem used_card (p : ℕ) (key : Fin u → ℕ) : (used p key).card ≤ u := by
  simpa [used] using (Finset.card_image_le (s := Finset.univ) (f := fun i => p + key i))

theorem touched_card (B : Bases) (key : Fin u → ℕ) : (touched B key).card ≤ 3*u := by
  unfold touched
  apply (Finset.card_union_le ..).trans
  have ab := Finset.card_union_le (used B.last key) (used B.winner key)
  have := used_card B.last key
  have := used_card B.winner key
  have := used_card B.best key
  omega

theorem writes_card (B : Bases) (key : Fin u → ℕ) (n : ℕ) :
    (writes B key n).card ≤ 12 + 3*u + n := by
  have sub : writes B key n ⊆ (insert 220 regs ∪ touched B key) ∪ rg B.out n := by
    intro a ha
    simp only [writes, output, regs, Finset.mem_union, Finset.mem_insert] at ha ⊢
    rcases ha with h | h | h | h | h
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr (.inr h)))
    · exact .inr h
  apply (Finset.card_le_card sub).trans
  apply (Finset.card_union_le ..).trans
  apply Nat.add_le_add
  · apply (Finset.card_union_le ..).trans
    exact Nat.add_le_add (by decide) (touched_card B key)
  · simp [rg]

theorem Layout.capacity_bound (lay : Layout W B u K) (h : a ∈ capacity B u K) : a < W.hi := by
  have := lay.keys.room
  have := lay.last.bound
  have := lay.winner.bound
  have := lay.best.bound
  have := lay.out.bound
  simp only [capacity, Finset.mem_union, mem_regs, Finset.mem_insert, mem_buffers, mem_tables] at h
  omega

/-- Added bit space of a physical prefix, relative to the arbitrary background.
A cell may be charged at most once, however often its key repeats. -/
theorem space_bound {E : Finset ℕ} (bound : ∀ a ∈ E, a < W.hi)
    (fr : SameOutside E m v) (small : Temporaries W m v) :
    ramSpace v ≤ ramSpace m + E.card * (addrBits W.hi + tempWidth W + 1) := by
  let fee (a : ℕ) (z : ℤ) := addrBits a + bitCount z + 1
  let extra := addrBits W.hi + tempWidth W + 1
  change (∑ a ∈ v.support, fee a (v a)) ≤ (∑ a ∈ m.support, fee a (m a)) + E.card * extra
  calc
    _ ≤ ∑ a ∈ v.support,
        ((if a ∈ m.support then fee a (m a) else 0) + if a ∈ E then extra else 0) := by
      apply Finset.sum_le_sum
      intro a ha
      by_cases eq : v a = m a
      · have mem : a ∈ m.support := Finsupp.mem_support_iff.mpr (eq ▸ Finsupp.mem_support_iff.mp ha)
        rw [eq, ite_eq_left mem]
        exact Nat.le_add_right ..
      · have mem : a ∈ E := by_contra fun h => eq (fr _ h)
        have wa : addrBits a ≤ addrBits W.hi := Nat.size_le_size (bound _ mem).le
        have wv := (small a).resolve_left eq
        rw [ite_eq_left mem]
        exact (Nat.add_le_add_right (Nat.add_le_add wa wv) 1).trans (Nat.le_add_left ..)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      apply Nat.add_le_add
      · apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact fun _ ha => (Finset.mem_filter.mp ha).2
        · exact fun _ _ _ => Nat.zero_le _
      · rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Finset.card_le_card fun _ ha => (Finset.mem_filter.mp ha).2)

def extraSpace (W : Window) (u : ℕ) := (12 + 4*u) * (addrBits W.hi + tempWidth W + 1)

theorem sparse_space (lay : Layout W B u K) (fit : Fits K w key score)
    (fr : SameOutside (writes B key (Winners.ids key score).length) m v)
    (small : Temporaries W m v) : ramSpace v ≤ ramSpace m + extraSpace W u := by
  have sub := writes_sub (B := B) fit (ids_le key score)
  apply (space_bound (fun _ ha => lay.capacity_bound (sub ha)) fr small).trans
  have := writes_card B key (Winners.ids key score).length
  have := ids_le key score
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : (writes B key
    (Winners.ids key score).length).card ≤ 12 + 4*u)) _

variable {P : Prog} {s y : CPU}

theorem peak_step (h : y ∈ (cpuStep P s).support) :
    y.peak ≤ max s.peak (ramSpace y.mem) := by
  unfold cpuStep FasterSVP.RAM.step at h
  split at h
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp h
    exact le_max_left ..
  · split at h
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp h
      exact le_max_left ..
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp h
      exact le_rfl
    · obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      exact le_rfl
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp h
      exact le_rfl

theorem peak_bound (bound : ∀ j ≤ k, ∀ z ∈ (execute P j s).support, ramSpace z.mem ≤ n)
    (hy : y ∈ (execute P k s).support) : y.peak ≤ max s.peak n := by
  induction k generalizing y with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact le_max_left ..
  | succ k ih =>
    have here := bound _ le_rfl _ hy
    rw [LinftySVP.Algorithm.run_add] at hy
    obtain ⟨v, hv, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    rw [LinftySVP.Algorithm.run_one] at hy
    exact (peak_step hy).trans (max_le (ih (fun j hj => bound j (by omega)) hv)
      (here.trans (le_max_right ..)))

#print axioms writes_card
#print axioms sparse_space
#print axioms peak_bound

end CVPRelease.WinnerRAM
