import ExactCVP.ReleaseTruncateDense
import ExactCVP.ReleaseTruncateSweep

/-!
# Instantiating a sweep with the selected, rounded block triples

The enumeration here is mathematical. It uses no optimal point or covering
witness. A covering witness is used later to locate a single position in
that enumeration. All block coordinates, including padding positions and
incorrect trial outputs, give points of the correct translate.
-/

namespace CVPRelease.Truncate

open CVP CVP.Recombination CVP.BlockSearch CVP.Sumset CVP.SameCode Finset
open CVP.Checks.AVW.Minimum
open scoped Pointwise Classical

noncomputable section

variable {E : Type*} {N : ℕ}

/-- Real list entries are repeated at the padded addresses prescribed by
the upstream block decomposition. -/
def entry (U : Finset E) (hU : U.Nonempty) (b : Fin (blocks #U N)) (j : Fin N) : U :=
  U.equivFin.symm (address hU.card_pos b j)

theorem entry_surjective (hN : 0 < N) {U : Finset E} (hU : U.Nonempty)
    {x : E} (hx : x ∈ U) :
    ∃ b j, (entry (N := N) U hU b j).val = x := by
  let i := U.equivFin ⟨x, hx⟩
  refine ⟨blockOf hN i, offsetOf hN i, ?_⟩
  rw [entry, address_inverse _ hN]
  exact congrArg Subtype.val (U.equivFin.symm_apply_apply ⟨x, hx⟩)

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A possible answer is a point of the original translate. -/
abbrev Candidate (L : AddSubgroup E) (t : E) := {x : E // x - t ∈ L}

/-- Global optimality, including ties. -/
def nearest (L : AddSubgroup E) (t : E) : Set (Candidate L t) :=
  {x | ∀ y : Candidate L t, ‖x.val‖ ^ 2 ≤ ‖y.val‖ ^ 2}

variable [DecidableEq E] {L : AddSubgroup E} {U V : Finset E} {u v p y : E}
  {k n : ℕ} {D a : ℝ}

/-- Each element specifies one padded block of each of W, Z, and V. -/
abbrev Tile (L : AddSubgroup E) (U V : Finset E) (N : ℕ) (i : E ⧸ L) :=
  Fin (blocks #(W L U i) N) × Fin (blocks #(Z L U i) N) × Fin (blocks #V N)

variable (hu : ParityTable L u U) (hv : ParityTable L v V) (hV : V.Nonempty)
  (edge : E → E → ℤ)

/-- The signed input uses one edge per ordered pair of consecutive parts.
Reading a returned coordinate does not require any claim of optimality. -/
def tileTask (hu : ParityTable L u U) (hv : ParityTable L v V) (hV : V.Nonempty)
    (edge : E → E → ℤ) {i : E ⧸ L} (hi : i ∈ labels L U) (b : Tile L U V N i) :
    Task N (Candidate L (u + v)) :=
  let w := entry (W L U i) (Recombination.nonempty hi).1 b.1
  let z := entry (Z L U i) (Recombination.nonempty hi).2 b.2.1
  let y := entry V hV b.2.2
  ⟨fun r s => edge (w r) (z s), fun s t => edge (z s) (y t), fun t r => edge (y t) (w r),
    fun q => ⟨(w q.1 : E) + z q.2.1 + y q.2.2,
      legal_sum hu.translated (w q.1).property (z q.2.1).property
        (hv.translated _ (y q.2.2).property) (by rw [sub_self]; exact L.zero_mem)⟩⟩

/-- Enumerate the dependent family of triples over the actual selected labels.
Mapping a list preserves multiplicities even if two tasks have identical data. -/
def selectedTasks (hu : ParityTable L u U) (hv : ParityTable L v V) (hV : V.Nonempty)
    (edge : E → E → ℤ) (N : ℕ) (coord : L ≃+ (Fin n → ℤ)) (φ : Draw k n) :
    List (Task N (Candidate L (u + v))) :=
  (univ : Finset (Σ i : ↥(selected L coord U φ), Tile L U V N i.val)).toList.map
    fun s => tileTask hu hv hV edge (mem_filter.mp s.1.property).1 s.2

theorem selectedTasks_length (N : ℕ) (coord : L ≃+ (Fin n → ℤ)) (φ : Draw k n) :
    (selectedTasks hu hv hV edge N coord φ).length =
      ∑ i ∈ selected L coord U φ, triples L U N #V i := by
  rw [selectedTasks, List.length_map, length_toList, card_univ, Fintype.card_sigma]
  simp only [Tile, card_block_triples]
  exact sum_coe_sort _ (triples L U N #V)

/-- Coverage locates a block and a genuine position in it. No trial has
yet been sampled, and the position need not win the tie break. -/
theorem selected_position (hN : 0 < N) (coord : L ≃+ (Fin n → ℤ)) (φ : Draw k n)
    (cover : covers coord U p φ) (hy : y ∈ V) :
    ∃ j ∈ selectedTasks hu hv hV edge N coord φ, ∃ q, (j.point q).val = p + y := by
  obtain ⟨i, hi, mem⟩ := cover
  obtain ⟨w, hw, z, hz, hwz⟩ := mem_add.mp mem
  have lab : i ∈ labels L U := (mem_filter.mp hi).1
  obtain ⟨b, r, hr⟩ := entry_surjective hN (Recombination.nonempty lab).1 hw
  obtain ⟨c, s, hs⟩ := entry_surjective hN (Recombination.nonempty lab).2 hz
  obtain ⟨d, t, ht⟩ := entry_surjective hN hV hy
  refine ⟨tileTask hu hv hV edge lab (b, c, d), ?_, (r, s, t), ?_⟩
  · exact List.mem_map.mpr ⟨⟨⟨i, hi⟩, (b, c, d)⟩, mem_toList.mpr (mem_univ _), rfl⟩
  · dsimp only [tileTask]
    rw [hr, hs, ht, hwz]

/-- It suffices that the integer edge totals encode the squared norms
up to a common positive factor. Only actual rectangle triples are tested. -/
def ExactEdges (L : AddSubgroup E) (U V : Finset E) (edge : E → E → ℤ) (scale : ℝ) : Prop :=
  ∀ i ∈ labels L U, ∀ w ∈ W L U i, ∀ z ∈ Z L U i, ∀ y ∈ V,
    ((edge w z + edge z y + edge y w : ℤ) : ℝ) = scale * ‖w + z + y‖ ^ 2

theorem selected_score {scale : ℝ} (exactEdges : ExactEdges L U V edge scale)
    (coord : L ≃+ (Fin n → ℤ)) (φ : Draw k n)
    (j : Task N (Candidate L (u + v))) (hj : j ∈ selectedTasks hu hv hV edge N coord φ)
    (q : Coord N) : (original j.ab j.bc j.ca q : ℝ) = scale * ‖(j.point q).val‖ ^ 2 := by
  obtain ⟨⟨i, b⟩, _, rfl⟩ := List.mem_map.mp hj
  have hi : i.val ∈ labels L U := (mem_filter.mp i.property).1
  exact exactEdges _ hi _ (entry _ (Recombination.nonempty hi).1 b.1 q.1).property
    _ (entry _ (Recombination.nonempty hi).2 b.2.1 q.2.1).property
    _ (entry _ hV b.2.2 q.2.2).property

include hu hv in
omit [DecidableEq E] in
/-- The lower endpoint bound applies to every point of the translate. -/
theorem candidate_lower (e : Endpoints L U V D a) (hp : p ∈ U) (hy : y ∈ V)
    (x : Candidate L (u + v)) : D ≤ ‖x.val‖ ^ 2 := by
  have diff : x.val - (p + y) ∈ L := by
    have h := L.sub_mem x.property (L.add_mem (hu.translated _ hp) (hv.translated _ hy))
    rwa [show x.val - (u + v) - (p - u + (y - v)) = x.val - (p + y) by abel] at h
  simpa only [add_sub_cancel] using (e.lower p hp y hy _ diff).1

/-- On every covering draw there is one selected block whose first
signed minimum is a global nearest point, including the case of ties. -/
theorem selected_optimal (hN : 0 < N) (coord : L ≃+ (Fin n → ℤ)) (φ : Draw k n)
    (cover : covers coord U p φ) (e : Endpoints L U V D a) (hp : p ∈ U) (hy : y ∈ V)
    (best : ‖p + y‖ ^ 2 ≤ D) {scale : ℝ} (pos : 0 < scale)
    (exactEdges : ExactEdges L U V edge scale) :
    ∃ j ∈ selectedTasks hu hv hV edge N coord φ, j.optimal (nearest L (u + v)) := by
  obtain ⟨j, hj, q, eq⟩ := selected_position hu hv hV edge hN coord φ cover hy
  refine ⟨j, hj, ?_⟩
  intro r first x
  have ord : (original j.ab j.bc j.ca r : ℝ) ≤ original j.ab j.bc j.ca q := by
    exact_mod_cast (first q).1
  rw [selected_score hu hv hV edge exactEdges coord φ j hj r,
    selected_score hu hv hV edge exactEdges coord φ j hj q, eq] at ord
  exact (le_of_mul_le_mul_left ord pos).trans (best.trans (candidate_lower hu hv e hp hy x))

end

#print axioms entry
#print axioms entry_surjective
#print axioms Candidate
#print axioms nearest
#print axioms Tile
#print axioms tileTask
#print axioms selectedTasks
#print axioms selectedTasks_length
#print axioms selected_position
#print axioms ExactEdges
#print axioms selected_score
#print axioms candidate_lower
#print axioms selected_optimal

end CVPRelease.Truncate
