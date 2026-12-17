import ExactCVP.ReleaseTableRowsLaw

/-!
# Using a projected table in its returned order

The local predicate `Suffix.Enumerates` expresses a one-to-one enumeration
of an actual finite set by all indices. The executable index lookup returns
integer coordinates. The inverse lattice coordinates occur only in proofs.
-/

namespace CVPRelease.TableRows

open CVP CVP.IntegerAveraging CVP.ListCard CVP.BinaryFiber CVP.RankGap GDD.Prob
open Front (Bits)

variable {p m B : ℕ}

/-- Read a coefficient row in the original output order. -/
def row (xs : List (Vec m)) (i : Fin xs.length) : Vec m := xs.get i

namespace Suffix

variable {α : Type*} {n : ℕ}

/-- Every member has exactly one index and every index names a member.
The index type can be empty. -/
def Enumerates (T : Finset α) (f : Fin n → α) : Prop :=
  Function.Injective f ∧ ∀ v, v ∈ T ↔ ∃ i, f i = v

/-- An indexed consumer can sum over the list in place of the finite set. -/
theorem Enumerates.sum {T : Finset α} {f : Fin n → α} (h : Enumerates T f)
    {S : Type*} [AddCommMonoid S] (g : α → S) :
    ∑ i, g (f i) = ∑ v ∈ T, g v := by
  apply Finset.sum_bij (fun i _ => f i)
  · exact fun i _ => (h.2 _).mpr ⟨i, rfl⟩
  · exact fun _ _ _ _ he => h.1 he
  · intro v hv
    obtain ⟨i, hi⟩ := (h.2 v).mp hv
    exact ⟨i, Finset.mem_univ _, hi⟩
  · exact fun _ _ => rfl

end Suffix

section List

variable {G : Type*} [AddCommGroup G] (b : G ≃+ Vec m) (xs : List (Vec m))

theorem indexed_mem_iff (v : G) :
    v ∈ decoded b xs ↔ ∃ i : Fin xs.length, b.symm (row xs i) = v := by
  rw [mem_decoded, List.mem_iff_get]
  refine exists_congr fun i => ?_
  rw [← b.injective.eq_iff (a := b.symm (row xs i)), AddEquiv.apply_symm_apply]
  rfl

/-- This interface characterizes both absence of repeats and exact range,
without asking for a chosen order on the group. -/
theorem enumerates_iff (T : Finset G) :
    Suffix.Enumerates T (fun i : Fin xs.length => b.symm (row xs i)) ↔
      xs.Nodup ∧ decoded b xs = T := by
  constructor
  · rintro ⟨hi, hm⟩
    refine ⟨List.nodup_iff_injective_get.mpr (fun i j hij =>
      hi (congrArg b.symm hij)), ?_⟩
    ext v
    exact (indexed_mem_iff b xs v).trans (hm v).symm
  · rintro ⟨hn, rfl⟩
    exact ⟨b.symm.injective.comp (List.nodup_iff_injective_get.mp hn), indexed_mem_iff b xs⟩

end List

section Matrix

variable {A : Matrix (Fin p) (Fin m) ℚ} (hA : LinearIndependent ℚ A.col)
    (t : Fin p → ℚ) {qSq : ℚ} {q : ℝ} (n₀ : ℕ) (order : Order m)
    (j w R : ℕ) (sample : Bits B → Vec m)

/-- For an exact table, the actual rows in their returned order enumerate the
entire closed window. No reordering, new witness or positive length is needed. -/
theorem rows_enumerate_iff (x : Tape m j w B R) :
    let xs := rows A t qSq n₀ order j w R sample x
    let T := Projected.A (groupOf A) (-Front.target t) q ((n₀ : ℝ)^3)
    Suffix.Enumerates T (fun i : Fin xs.length => (Front.coordinates hA).symm (row xs i)) ↔
      decoded (Front.coordinates hA) xs = T :=
  (enumerates_iff ..).trans (and_iff_right (rows_nodup ..))

/-- On success, the normalizing sum over row indices has exactly the desired
value, with even equal-weight points counted separately. -/
theorem normalizer_of_correct (x : Tape m j w B R)
    (ok : decoded (Front.coordinates hA) (rows A t qSq n₀ order j w R sample x) =
      Projected.A (groupOf A) (-Front.target t) q ((n₀ : ℝ)^3)) :
    let xs := rows A t qSq n₀ order j w R sample x
    let weight := Projected.w (groupOf A) (-Front.target t) q
    let Z := ∑ i : Fin xs.length, weight ((Front.coordinates hA).symm (row xs i))
    Z = ∑ v ∈ Projected.A (groupOf A) (-Front.target t) q ((n₀ : ℝ)^3), weight v ∧
      0 < Z := by
  have he := ((rows_enumerate_iff hA t n₀ order j w R sample x).mpr ok).sum
    (Projected.w (groupOf A) (-Front.target t) q)
  exact ⟨he, (Projected.sum_A_pos _ _ _ (by positivity)).trans_eq he.symm⟩

variable (hsq : (qSq : ℝ) = q ^ 2)

include hsq

/-- Every actual window point seen on the tape survives, including on tapes
that miss a global minimizer and consequently retain extra rows. -/
theorem keep_observed (x : Tape m j w B R) {v : groupOf A}
    (hv : v ∈ Projected.A (groupOf A) (-Front.target t) q ((n₀ : ℝ)^3))
    (hseen : Front.coordinates hA v ∈ raw order j w R sample x) :
    Front.coordinates hA v ∈ rows A t qSq n₀ order j w R sample x := by
  let M : Maps (15 * 0) m := fun i => Fin.elim0 i
  rw [← mem_decoded, decoded_rows_eq_table hA t hsq n₀ order M]
  apply Cover.keep_of_le
  · rw [← raw_map _ _ _ order (Front.layout_split hA order), mem_map_symm]
    exact hseen
  · exact (Projected.mem_A ..).mp hv

theorem enumerate_iff_covered (x : Tape m j w B R) :
    let xs := rows A t qSq n₀ order j w R sample x
    let T := Projected.A (groupOf A) (-Front.target t) q ((n₀ : ℝ)^3)
    Suffix.Enumerates T (fun i : Fin xs.length => (Front.coordinates hA).symm (row xs i)) ↔
      ∀ v ∈ T, Front.coordinates hA v ∈ raw order j w R sample x :=
  (rows_enumerate_iff hA t n₀ order j w R sample x).trans
    (rows_correct_iff hA t hsq n₀ order j w R sample x)

variable (M : Maps (15 * 0) m)

/-- Exact success probability for every fixed repetition count. -/
theorem enumeration_probability :
    eventProb (Poisson.uniform (Tape m j w B R))
      {x | let xs := rows A t qSq n₀ order j w R sample x
           Suffix.Enumerates (Projected.A (groupOf A) (-Front.target t) q ((n₀ : ℝ)^3))
             (fun i : Fin xs.length => (Front.coordinates hA).symm (row xs i))} =
    eventProb (Cover.tableLaw (Front.layout hA order) M (Front.coordinates hA) order
      (Front.target t) q n₀ (Front.groups j) j w sample R)
      {Projected.A (groupOf A) (-Front.target t) q ((n₀ : ℝ)^3)} := by
  rw [← rows_law hA t hsq, eventProb_map]
  congr 1
  ext x
  exact rows_enumerate_iff hA t n₀ order j w R sample x

/-- Only this quantitative corollary requires the analytic hypotheses of
Cover.success. The entire confidence budget is spent on independent trees. -/
theorem rows_success {Q s' : ℝ}
    (hj : 3 ≤ j) (hw : (2 * (j + 1) + 1) * (j + 1) + 4 ≤ w)
    (hq : 0 < q) (hn₀ : 4 ≤ n₀) (hQ : 2 * (n₀ : ℝ) ≤ Q) (hscale : Q ^ 2 * q ≤ s')
    (light : 2 * Front.groups j * mass (groupOf A : Set (FixedMoves.Ambient p)) s' ≤ (2 : ℝ)^w)
    (prec : ((2 ^ (m + 4 * w) : ℕ) : ℝ) *
      tvDist (TreeHit.leaf (d := 0) (Front.layout hA order) M (Front.coordinates hA)
        (Front.target t) (Cover.width_pos hq hn₀ hQ hscale) (j + 1))
        ((Poisson.uniform (Bits B)).map sample) ≤ 1 / (2 : ℝ) ^ w / 16)
    (k : ℕ) :
    1 - 1 / (2 : ℝ)^k ≤
      eventProb (Poisson.uniform (Tape m j w B (Cover.repetitions m w k)))
        {x | let xs := rows A t qSq n₀ order j w (Cover.repetitions m w k) sample x
             Suffix.Enumerates (Projected.A (groupOf A) (-Front.target t) q ((n₀ : ℝ)^3))
               (fun i : Fin xs.length => (Front.coordinates hA).symm (row xs i))} := by
  rw [enumeration_probability hA t n₀ order j w _ sample hsq M]
  exact Cover.success _ M _ order _ sample hj (Front.groups_eq j) hw hq hn₀ hQ hscale
    light prec k

end Matrix

#print axioms row
#print axioms Suffix.Enumerates
#print axioms Suffix.Enumerates.sum
#print axioms indexed_mem_iff
#print axioms enumerates_iff
#print axioms rows_enumerate_iff
#print axioms normalizer_of_correct
#print axioms keep_observed
#print axioms enumerate_iff_covered
#print axioms enumeration_probability
#print axioms rows_success

end CVPRelease.TableRows
