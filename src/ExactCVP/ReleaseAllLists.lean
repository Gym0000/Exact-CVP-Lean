import ExactCVP.ReleaseCorrectLength
import ExactCVP.ReleaseNetBounds
import ExactCVP.ReleaseWeakStable

/-!
# Uniform word and scan bounds for every list requested by the driver

The movement table is shared. Its size in a request is charged at the
requested depth, including after an erroneous sequence of guest replies.
-/
namespace CVPRelease.AllLists
open CVP CVP.Parameters CVP.IntegerAveraging ForestInput CorrectLength
open Spec (Basis Coeff)

variable {m n W L d a b : ℕ} {c : CVP.Parameters.Schedule} {A : Basis m n}
    {t : Fin m → ℚ} {q margin : ℚ} {us ys xs : List (Coeff n)}
    {S : FasterSVP.RAM.Program} {U : Cost}

def outBits (m n W L : ℕ) :=
  max (RecursiveWidth.width m n W) (NetBounds.gridBits m n L) + 2 * fuel m n W n

theorem movement (hl : (Spec.svpBits A).length ≤ L)
    (path : us ∈ (moving A RecPlan.fair (NetCall.service S U) c b).support) (d : ℕ) :
    Bounded (NetBounds.gridBits m n L) (prefixOf A d b us) := by
  rw [moving_law] at path
  have step := ((NetBounds.envelope hl).sample S U _ _ us path).2
  intro x hx
  exact ForestBound.fits_iff_size.mpr
    (step x (List.mem_cons_of_mem _ (List.mem_of_mem_take hx))).1

theorem prefix_size (A : Basis m n) (d b : ℕ) (us : List (Coeff n)) :
    let H := Moves.height A (Moves.gridExponent A)
    (prefixOf A d b us).length ≤ 75497472 * (H+17)*(H+1)^2*(H+b+2)*2^(132*d) := by
  intro H
  rw [prefixOf,List.length_take]
  exact (min_le_left ..).trans (WeakStable.count H d b)

theorem cap_le (ha : ∀ i j, Spine.Fits W (A i j))
    (mem : q ∈ GridSolve.positions A d) (hQ : Spine.Fits W q) :
    CleanList.cap A d q ≤ fuel m n W n := by
  have cut := GridSolve.saved A mem
  have hd := Nat.size_le_size (by omega : d ≤ n)
  exact (CorrectLength.cap_le A ha hQ d).trans (by unfold fuel; omega)

theorem lists (ok : Regime.Valid c n) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ i j, Spine.Fits W (A i j)) (ht : ∀ i, Spine.Fits W (t i))
    (mem : q ∈ GridSolve.positions A d) (hQ : Spine.Fits W q)
    (hl : (Spec.svpBits A).length ≤ L)
    (path : us ∈ (moving A RecPlan.fair (NetCall.service S U) c b).support)
    (got : ys ∈ (ListProgram.given A t q margin RecPlan.fair d a b us).support) :
    ys.length ≤ 2^(a+18*d) ∧ (ys.map NearTable.parity).Nodup ∧ ys.Nodup ∧
    Bounded (outBits m n W L) ys ∧
    ∃ rs ∈ (raw A t q RecPlan.fair d a b).support,
      ys = ListProgram.finish A t q margin d a b (us,rs) ∧
      rs.length ≤ count n b * 2^(a+19*d+4*padding n) ∧
      (rs.map (fun x =>
        (CleanList.correct A t (prefixOf A d b us) (CleanList.cap A d q) x).2)).sum ≤
        rs.length*fuel m n W n := by
  rw [ListProgram.given, PMF.monad_map_eq_map] at got
  obtain ⟨rs,rawPath,rfl⟩ := (PMF.mem_support_map_iff ..).mp got
  have cap := ListProgram.cap A t q margin d a b (us,rs)
  have hb := cap_le ha mem hQ
  have roots : Bounded (RecursiveWidth.width m n W) rs :=
    fun x hx i => (TotalWidth.raw_width ok hA ha ht mem hQ rawPath x hx i).2
  have all := CorrectLength.program A t q margin d a (movement hl path d) roots
  refine ⟨cap.1,cap.2,List.Nodup.of_map _ cap.2,?_,rs,rawPath,rfl,?_,?_⟩
  · intro x hx
    exact wider (all x hx) (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hb) _)
  · exact GeneralForest.length A t q rawPath
  · exact (scans A t _ rs _).trans (Nat.mul_le_mul_left rs.length hb)

theorem direct (ok : Regime.Valid c n) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ i j, Spine.Fits W (A i j)) (ht : ∀ i, Spine.Fits W (t i))
    (mem : q ∈ GridSolve.positions A (cold c n)) (hQ : Spine.Fits W q)
    (hl : (Spec.svpBits A).length ≤ L)
    (path : us ∈ (moving A RecPlan.fair (NetCall.service S U) c 4).support)
    {z} (got : z ∈ (GridSolve.direct A t RecPlan.fair c us q).support) :
    ForestBound.Fits (outBits m n W L) z := by
  rw [GridSolve.direct,PMF.monad_map_eq_map] at got
  obtain ⟨rs,rmem,rfl⟩ := (PMF.mem_support_map_iff ..).mp got
  by_cases no : rs = []
  · rw [no,CleanList.choose_nil]
    exact fun _ => Nat.two_pow_pos _
  obtain ⟨j,hj,_⟩ := (CleanList.choose_first A t no).2
  exact (lists ok hA ha ht mem hQ hl path rmem).2.2.2.1 _ (List.mem_of_getElem? hj)

end CVPRelease.AllLists
