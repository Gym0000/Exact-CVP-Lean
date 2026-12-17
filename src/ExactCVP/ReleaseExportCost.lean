import ExactCVP.ReleaseExportGuard

/-!
# Pathwise charging

The logical interval includes the header. Its embedding in the physical
data lane is injective. Zeros can be inserted into the summation at no
cost even if most of the interval is absent from the sparse support.
-/

namespace CVPRelease.Export

open Guest
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {F out pc cap n j : ℕ} {g m : Memory} {xs : List ℕ}

theorem mem_sources {a : ℕ} :
    a ∈ sources F n ↔ ∃ i < n, a = data F (i+1) := by
  induction n with
  | zero => simp [sources]
  | succ n ih =>
    rw [sources, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨n, by omega, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · exact .inr ⟨i, lt, rfl⟩
      · exact .inl rfl

theorem sources_nodup (F n : ℕ) : (F :: sources F n).Nodup := by
  rw [List.nodup_cons]
  constructor
  · rw [mem_sources]
    rintro ⟨i, _, eq⟩
    unfold data at eq
    omega
  · induction n with
    | zero => exact List.nodup_nil
    | succ n ih =>
      rw [sources, List.nodup_cons, mem_sources]
      refine ⟨?_, ih⟩
      rintro ⟨i, hi, eq⟩
      unfold data at eq
      omega

def payloadBits (n : ℕ) (g : Memory) : ℕ :=
  ∑ i ∈ Finset.range n, bits (g (i+1))

theorem physical_sum (im : Image F g xs m) (n : ℕ) :
    (∑ a ∈ (Finset.range (n+1)).image (data F), bits (m a)) =
      bits (g 0) + payloadBits n g := by
  rw [Finset.sum_image (by intro i _ j _ eq; unfold data at eq; omega)]
  simp only [im.values]
  rw [Finset.sum_range_succ', Nat.add_comm, payloadBits]

/-- No multiplicity for repeated journal entries, and no per-word maximum. -/
theorem read_bits_le_space (n : ℕ) (g : Memory) :
    bits (g 0) + payloadBits n g ≤ space g := by
  let r := Finset.range (n+1)
  calc
    _ = ∑ a ∈ r, bits (g a) := by
      unfold r
      rw [Finset.sum_range_succ', Nat.add_comm, payloadBits]
    _ ≤ ∑ a ∈ r ∪ g.support, bits (g a) :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ a ∈ g.support, bits (g a) := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro a _ ha
      rw [Finsupp.notMem_support_iff.mp ha]
      rfl
    _ ≤ space g := by
      change _ ≤ ∑ a ∈ g.support, (addressBits a + bits (g a) + 1)
      exact Finset.sum_le_sum fun _ _ => by omega

theorem physical_bits_le_space (im : Image F g xs m) (n : ℕ) :
    (∑ a ∈ (Finset.range (n+1)).image (data F), bits (m a)) ≤ space g := by
  rw [physical_sum im]
  exact read_bits_le_space n g

def scale (F pc : ℕ) : ℕ := 1 + addressBits F + addressBits pc

theorem roundCost_le (room : out + 1 + cap ≤ F) (le : j < cap) (v : ℤ) :
    roundCost F out pc j v ≤ 200 * scale F pc + 2 * bits v := by
  have bj : addressBits (j+1) ≤ addressBits F := Nat.size_le_size (by omega)
  have bo : addressBits out ≤ addressBits F := Nat.size_le_size (by omega)
  have bd : addressBits (out+(j+1)) ≤ addressBits F := Nat.size_le_size (by omega)
  have bt := Address.double_bits (j+1)
  have bs := Address.data_bits F (j+1)
  have a : addressBits (pc+12) ≤ addressBits pc + 4 + 1 := Clear.bits_add_le pc 12
  have b : addressBits (pc+10) ≤ addressBits pc + 4 + 1 := Clear.bits_add_le pc 10
  unfold roundCost bodyCost scale
  omega

theorem exitCost_le (F pc : ℕ) : exitCost pc ≤ 30 * scale F pc := by
  have a : addressBits (pc+12) ≤ addressBits pc + 4 + 1 := Clear.bits_add_le pc 12
  have b : addressBits (pc+20) ≤ addressBits pc + 5 + 1 := Clear.bits_add_le pc 20
  unfold exitCost scale
  omega

theorem loopCost_le (room : out + 1 + cap ≤ F) (le : n ≤ cap) :
    loopCost F out pc n g ≤
      30 * scale F pc + 200 * (n * scale F pc) + 2 * payloadBits n g := by
  calc
    _ ≤ 30 * scale F pc + ∑ j ∈ Finset.range n,
        (200 * scale F pc + 2 * bits (g (j+1))) :=
      Nat.add_le_add (exitCost_le F pc) (Finset.sum_le_sum fun _ hj =>
        roundCost_le room ((Finset.mem_range.mp hj).trans_le le) _)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        ← Finset.mul_sum, payloadBits]
      ring

/-- A separate one-time charge for the comparison with the journal length.
The short-circuit paths do not access that register at all. -/
def countBits (cap logLen : ℕ) (z : ℤ) : ℕ :=
  if 0 ≤ z ∧ z ≤ (cap : ℤ) then addressBits logLen else 0

theorem guardCost_le (hc : cap ≤ F) (pc logLen : ℕ) (z : ℤ) :
    guardCost F pc cap logLen z ≤
      160 * scale F pc + 7 * bits z + 2 * countBits cap logLen z := by
  have a : addressBits (pc+19) ≤ addressBits pc + 5 + 1 := Clear.bits_add_le pc 19
  have b : addressBits cap ≤ addressBits F := Nat.size_le_size hc
  have c : bits (0-z) ≤ bits z + 1 :=
    bits_sub_bound _ _ (Nat.zero_le _) le_rfl
  have d : bits (z-cap) ≤ bits z + addressBits cap + 1 :=
    bits_sub_bound _ _ (Nat.le_add_right ..) (Nat.le_add_left ..)
  have e : bits (z-logLen) ≤ bits z + addressBits logLen + 1 :=
    bits_sub_bound _ _ (Nat.le_add_right ..) (Nat.le_add_left ..)
  unfold guardCost branchCost probeCost countCost countBits scale
  dsimp only
  split_ifs <;> omega

/-- The width of register 221 is counted at most twice, outside the loop.
The multiplier of the guest space is independent of all dimensions. -/
def budget (F pc cap logLen : ℕ) (g : Memory) : ℕ :=
  224 * ((1 + min cap logLen) * scale F pc) + 8 * space g + 2 * countBits cap logLen (g 0)

theorem bill_le (room : out + 1 + cap ≤ F) (pc logLen : ℕ) (g : Memory) :
    bill F out pc cap logLen g ≤ budget F pc cap logLen g := by
  have guard := guardCost_le (show cap ≤ F by omega) pc logLen (g 0)
  have bo : addressBits out ≤ addressBits F := Nat.size_le_size (by omega)
  have width : addressBits out + 1 ≤ scale F pc := by unfold scale; omega
  have reads := read_bits_le_space (g 0).toNat g
  rw [bill, budget, Nat.add_mul, Nat.one_mul]
  split
  · next ok =>
      unfold Valid at ok
      have le : (g 0).toNat ≤ min cap logLen := by omega
      have mono := Nat.mul_le_mul_right (scale F pc) le
      have loop := loopCost_le (pc := pc) (g := g) room (le.trans (min_le_left ..))
      unfold acceptCost
      omega
  · unfold rejectCost
    omega

theorem steps_le_bill (F out pc cap logLen : ℕ) (g : Memory) :
    steps cap logLen (g 0) ≤ bill F out pc cap logLen g := by
  have guard : guardSteps cap (g 0) ≤ guardCost F pc cap logLen (g 0) := by
    unfold guardSteps guardCost probeCost
    dsimp only
    split_ifs <;> omega
  let n := (g 0).toNat
  have rounds : 8 * n ≤ ∑ j ∈ Finset.range n, roundCost F out pc j (g (j+1)) := by
    rw [Nat.mul_comm]
    simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.range n) (f := fun _ => 8)
        (g := fun j => roundCost F out pc j (g (j+1))) fun _ _ => by unfold roundCost; omega)
  rw [steps, bill]
  apply Nat.add_le_add guard
  split
  · unfold loopSteps loopCost exitCost acceptCost
    dsimp only [n] at rounds
    omega
  · unfold rejectCost
    omega

end CVPRelease.Export
