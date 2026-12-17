module

public import CVPBase.Selection
public import CVPBase.Arithmetic.Width
import Mathlib.Order.Int.LeastGreatest

/-!
# Exact selection on the original rectangular problem

The table is nonempty and has no implicit zero entry. Repeated records
are allowed. There is no rank or probabilistic assumption on the input to
the selector. The physical result below concerns the preloaded score scan.
-/

@[expose] public section
namespace CVP.Candidates

open CVPBase.Distance CVPBase.Selection LinftySVP.Algorithm

variable {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (a : Fin n → ℤ) (xs : List (Fin n → ℤ))

def Closest : Prop := ∀ z, squared B t a ≤ squared B t z

/-- A witness exists by minimization of a nonnegative integer, even
for a rectangular or rank-deficient input. It is not an input to the RAM. -/
theorem exists_closest : ∃ z, Closest B t z := by
  have bounded : ∃ b : ℤ, ∀ k, k ∈ Set.range (key B t) → b ≤ k := by
    refine ⟨0, ?_⟩
    rintro _ ⟨c, rfl⟩
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨_, ⟨z, rfl⟩, h⟩ :=
    Int.exists_least_of_bdd bounded ⟨key B t 0, 0, rfl⟩
  exact ⟨z, fun w => (key_le_iff B t z w).mp (h _ ⟨w, rfl⟩)⟩

def position : ℕ := (firstMin (key B t a) (xs.map (key B t))).1

/-- Reading back an occurrence is a mathematical operation at this layer. -/
def best : Fin n → ℤ := (a :: xs)[position B t a xs]?.getD a

theorem best_spec :
    (a :: xs)[position B t a xs]? = some (best B t a xs) ∧
    ∀ j z, (a :: xs)[j]? = some z →
      squared B t (best B t a xs) ≤ squared B t z ∧
      (squared B t (best B t a xs) = squared B t z → position B t a xs ≤ j) := by
  have h : FirstAt (squared B t) (a :: xs) (position B t a xs) :=
    firstAt_by_key _ _ (key_le_iff B t) a xs
  obtain ⟨z, hz, hmin⟩ := h
  have eq : best B t a xs = z := by rw [best, hz]; rfl
  rw [eq]
  exact ⟨hz, hmin⟩

theorem best_le (z : Fin n → ℤ) (hz : z ∈ a :: xs) :
    squared B t (best B t a xs) ≤ squared B t z := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hz
  exact ((best_spec B t a xs).2 j z hj).1

theorem closest_iff :
    Closest B t (best B t a xs) ↔ ∃ z ∈ a :: xs, Closest B t z := by
  constructor
  · exact fun h => ⟨_, List.mem_of_getElem? (best_spec B t a xs).1, h⟩
  · rintro ⟨z, hz, h⟩ w
    exact (best_le B t a xs z hz).trans (h w)

/-- Universal probability transfer, including dependent tables, random
lengths, and duplicates. This observes the index in register 11. -/
theorem observed_success (μ : PMF ((Fin n → ℤ) × List (Fin n → ℤ)))
    (base : ℕ) (hb : 12 ≤ base) :
    (μ.bind (observe (key B t) base)).toOuterMeasure {o | ∃ z, o = some z ∧ Closest B t z} =
      μ.toOuterMeasure {q | ∃ z ∈ q.1 :: q.2, Closest B t z} :=
  success_eq_hit _ _ (key_le_iff B t) μ base hb

/-- A preloaded score scan is charged using a uniform bound on matrix,
target and coefficient widths, independently of the number of records. -/
theorem placed (base g v : ℕ) (hb : 12 ≤ base)
    (matrix : ∀ i j, (B i j).num.natAbs.size ≤ g)
    (target : ∀ i, (t i).num.natAbs.size ≤ g)
    (coeff : ∀ z ∈ a :: xs, ∀ j, (z j).natAbs.size ≤ v) :
    let w := keyWidth B t g v
    let mem := Program.pack base ((a :: xs).map (key B t))
    ∃ s, run Program.host (Program.fuel xs.length) (init mem) = PMF.pure s ∧
      s.halted = true ∧ s.mem 11 = ↑(position B t a xs) ∧
      s.mem 10 = key B t (best B t a xs) ∧
      (a :: xs)[(s.mem 11).toNat]? = some (best B t a xs) ∧
      (∀ i, 12 ≤ i → s.mem i = mem i) ∧
      s.time ≤ Program.costBound base xs.length w ∧
      s.peak ≤ (xs.length + 3) * (2 * Program.widthBound 3 base xs.length w + 1) +
        2 * s.time := by
  intro w mem
  have hw : ∀ y ∈ key B t a :: xs.map (key B t), bits y ≤ w := by
    rw [← List.map_cons]
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact key_size B t z matrix target (coeff z hz)
  have input := Program.table_pack base hb (key B t a) (xs.map (key B t))
  obtain ⟨s, run, halt, val, idx, frame, cost, peak⟩ := Program.host_correct input hw
  have footprint := Program.space_pack base hb _ _ hw
  rw [List.length_map] at run cost footprint
  have hval := (firstMin_spec (key B t a) (xs.map (key B t))).1
  have picked := (best_spec B t a xs).1
  unfold position at picked
  rw [← List.map_cons, List.getElem?_map, picked] at hval
  refine ⟨s, run, halt, idx, val.trans (Option.some.inj hval).symm, ?_, frame, cost,
    peak.trans (Nat.add_le_add_right footprint _)⟩
  rw [idx, Int.toNat_natCast]
  exact (best_spec B t a xs).1

end CVP.Candidates
