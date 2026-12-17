import ExactCVP.ReleaseTileCountText

/-!
# From selected geometric labels to physical row counts

An enumeration may use any order. Permutation of the selected finset's
list enforces membership, completeness and uniqueness all at once.
Distinct labels with equal pairs of cardinalities remain distinct groups.
-/

namespace CVPRelease.TileCount

open CVP.BlockSearch BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Recombination CVP.Sumset Truncate Finset
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
    {L : AddSubgroup E} {n b : ℕ} {U V : Finset E} {x y : E}
    {coord : L ≃+ (Fin n → ℤ)} {φ : Draw (Nat.log 2 #U) n} {order : List (E ⧸ L)}

/-- Only the cardinalities of the deduplicated midpoint and difference
tables appear in memory. No quotient-group operation is a RAM primitive. -/
noncomputable def groupRows (L : AddSubgroup E) (U : Finset E) (order : List (E ⧸ L)) : Rows :=
  order.map fun i => (#(W L U i), #(Z L U i))

theorem groupRows_length (enum : order.Perm (selected L coord U φ).toList) :
    (groupRows L U order).length = #(selected L coord U φ) := by
  rw [groupRows, List.length_map, enum.length_eq, Finset.length_toList]

theorem total_selected (V : Finset E) (enum : order.Perm (selected L coord U φ).toList) :
    total n #V (groupRows L U order) = Meter.blocks coord U V φ := by
  rw [total, groupRows, List.map_map]
  change (order.map (triples L U (side n) #V)).sum = _
  rw [(enum.map (triples L U (side n) #V)).sum_eq, Finset.sum_map_toList]
  rfl

theorem schedules_selected (V : Finset E) (enum : order.Perm (selected L coord U φ).toList) :
    scheduleCount n #V (groupRows L U order) = Meter.blocks coord U V φ := by
  rw [← total_schedules, total_selected V enum]

/-- The actual dense sweep has this length, including padded final tiles. -/
theorem tasks_selected (hu : ParityTable L x U) (hv : ParityTable L y V)
    (hV : V.Nonempty) (edge : E → E → ℤ) (enum : order.Perm (selected L coord U φ).toList) :
    total n #V (groupRows L U order) =
      (selectedTasks hu hv hV edge (side n) coord φ).length := by
  rw [total_selected V enum, selectedTasks_length]
  rfl

/-- For a translated table even the group field bounds follow from
the input pair count. Each selected label has at least one pair and
each of its two coordinate images has at most as many rows as pairs. -/
theorem fields_of_pairs (enum : order.Perm (selected L coord U φ).toList)
    (tr : ∀ z ∈ U, z-x ∈ L) (width : pairCount coord x U φ < 2^b) :
    Fields b (groupRows L U order) := by
  have sum : (∑ i ∈ selected L coord U φ, #(group L U i)) < 2^b := by
    rw [← lookup_count coord φ tr]
    exact width
  constructor
  · rw [groupRows_length enum]
    apply lt_of_le_of_lt _ sum
    calc
      _ = ∑ _i ∈ selected L coord U φ, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi => Finset.card_pos.mpr
        (label_iff.mp (Finset.mem_filter.mp hi).1)
  · intro row hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    have mem := Finset.mem_toList.mp (enum.mem_iff.mp hi)
    have small : #(group L U i) < 2^b :=
      lt_of_le_of_lt (Finset.single_le_sum (f := fun j => #(group L U j))
        (fun _ _ => Nat.zero_le _) mem) sum
    exact ⟨lt_of_le_of_lt Finset.card_image_le small, lt_of_le_of_lt Finset.card_image_le small⟩

variable {w : Window} {m : Memory} {p base : ℕ}

/-- On the taken branch, memory realizes some exact enumeration. -/
def SelectedStream (w : Window) (b : ℕ) (m : Memory) (p base : ℕ)
    (coord : L ≃+ (Fin n → ℤ)) (U : Finset E) (φ : Draw (Nat.log 2 #U) n) : Prop :=
  ∃ order : List (E ⧸ L), order.Perm (selected L coord U φ).toList ∧
    Stream w b m p base (groupRows L U order)

/-- A concrete heap layout for the translated case. No width assumptions
on either image cardinality, group count or computed sum are needed. -/
theorem selectedStream_of_heap (enum : order.Perm (selected L coord U φ).toList)
    (tr : ∀ z ∈ U, z-x ∈ L) (width : pairCount coord x U φ < 2^b)
    (heap : 256 < base) (stop : base + 2 * #(selected L coord U φ) ≤ w.hi)
    (high : 256 < p) (low : p < w.hi) (dest : m 206 = (p : ℤ))
    (start : m 207 = (base : ℤ)) (groups : m 208 = (#(selected L coord U φ) : ℤ))
    (data : WordsAt m base (encodeRows (groupRows L U order))) :
    SelectedStream w b m p base coord U φ := by
  rw [← groupRows_length enum] at stop groups
  exact ⟨order, enum, Source.above (fields_of_pairs enum tr width) heap stop,
    high, low, dest, start, groups, data⟩

#print axioms total_selected
#print axioms schedules_selected
#print axioms tasks_selected
#print axioms fields_of_pairs
#print axioms selectedStream_of_heap

end CVPRelease.TileCount
