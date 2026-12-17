import ExactCVP.ReleaseForestBound
import ExactCVP.ReleaseHeadRate
import ExactCVP.ReleaseLayerOriginal
import ExactCVP.ReleaseAuxFinish
import ExactCVP.ReleaseRecursiveWidth
import ExactCVP.ReleaseFuelRate
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseRootDigitsConsumer
import ExactCVP.ReleaseRootDigitsRates
import ExactCVP.ReleaseRootDigitsBoundary

/-!
# Additive bit growth of every raw root

For ambient dimension m, column count l = 15*d+r and original parameter
n > 0, use W for the numerator magnitudes and denominators of the matrix
and target, V for those of the positive variance, and Y for the magnitude
bits of the supplied child. J is the actual depth including the root.
The maximum magnitude width is bounded by Y + increment m l n W V J.
The signed integer representation needs one further bit.

* `release` gives the conditional result for every occurrence. The exact
  polynomial is expanded in `increment_eq`. The independent majorants
  with and without J have degrees seven and nine. `width` scans the actual
  inputs and `from_input` uses just independence and positivity.
* `tape` includes the online pairing history. `support_iff` gives both
  directions of the finite-tape characterization. `chain_step` and
  `chain_emit` carry any old offset unchanged through a projected suffix.
  `recursive` handles the actual child builder and the final binary forest.
* `actual_rate` and `program_rate` bound families using the input wire.
  `rate_zero` uses the separate numerical arguments.
* `readback` applies to any exit law with the required marginal. `execute`
  and `original` retain the installed programs and their cost expressions.
  `aux_execute` supplies the width to the auxiliary clock. `readback_price`
  and `Priced.linked` connect to the list caller at its own entry.
* `empty_child` proves a zero magnitude bound, even when a root is emitted.
  `Witness.empty_program` and `Witness.zero_child` exhibit the two distinct
  zero cases. `Witness.sharp` realizes growth from k+1 to k+4 magnitude bits
  on one fixed unreduced instance for every k.

Compile ReleaseRootDigits with suffixes Reader, Forest, Budget, Aux, Chain,
Program, Readback, Layer, Fuel, Consumer, Rates, Routes, Attained, Sharp,
Boundary, then this entry file.
-/

namespace CVPRelease.RootDigits

open CVP.Parameters
open Spec (Basis Coeff)
open ScalarBounds (signedBits)
open FinishRate (rowWidth)
open CVPBase.Encoding (encode)

variable {m d r n W V Y : ℕ} {A : Basis m (15*d+r)} {t : Fin m → ℚ} {Q : ℚ}

/-- All conditional lists and all raw occurrences. The sampler may use any
matrix, any fallback row and any scalar outcome. There is no restriction on
the cut, on the order of the independent columns or on the child length. -/
theorem release (full : LinearIndependent ℚ A.col)
    (ha : ∀ i j, Spine.Fits W (A i j)) (ht : ∀ i, Spine.Fits W (t i))
    (pos : 0 < Q) (hv : Spine.Fits V Q) (hn : 0 < n)
    (xs : Child A Q n) (hy : ∀ y ∈ xs, ∀ j, (y j).natAbs.size ≤ Y) :
    let l := 15*d+r
    let i := (Projector.step A Q n).index
    let J := Forest.depth A Q n + 1
    let G := increment m l n W V J
    let U := Y + G
    0 < V ∧ 0 < i ∧ J = 24*ell n*i ∧ J ≤ 24*n^4 ∧
    0 < Pick.qSq Q n i ∧ Spine.Fits (V+J) (Pick.qSq Q n i) ∧
    2 ≤ G ∧ G ≤ 64 * (m+l+n+W+V+J+1)^7 ∧
    G ≤ budget m l n W V ∧ budget m l n W V ≤ 128 * (m+l+n+W+V+1)^9 ∧
    width A t Q n xs ≤ U ∧
    ∀ a R, ∀ zs ∈ (Forest.forest A t Q RecPlan.fair n a R xs).support,
      zs.length ≤ R * 2^(a+19*d+4*padding n) ∧
      rowWidth zs ≤ width A t Q n xs ∧
      (∀ z ∈ zs, ∀ j, (z j).natAbs.size ≤ U ∧ (z j).natAbs < 2^U ∧
        signedBits (z j) ≤ U+1) ∧
      (∀ h : Fin zs.length, LevelBits.suffixWidth (zs.get h) ≤ U) ∧
      (encode (zs.flatMap List.ofFn)).length ≤ zs.length * (l * (2*U+2)) ∧
      ∀ {p}, ∀ D : AuxFinish.Problem p l, D.width zs ≤ AuxFinish.commonWidth D U := by
  intro l i J G U
  have dep : J = 24*ell n*i := levels A Q hn
  have win : Spine.Fits (V+J) (Pick.qSq Q n i) := by rw [dep]; exact window hv n i
  have hd : J ≤ depthCap n := depth_le A Q hn
  have bound : width A t Q n xs ≤ U := Nat.add_le_add (rows_iff.mp hy)
    (increment_mono le_rfl le_rfl le_rfl (LevelBits.inputWidth_le_iff.mpr ⟨ha,ht⟩)
      (CenterBits.fits_iff.mp hv) le_rfl)
  refine ⟨variance_positive hv, (TotalWidth.index_bounds A Q hn).1, dep, hd,
    RecursiveWidth.window_pos pos n i, win, increment_positive .., increment_le ..,
    increment_mono le_rfl le_rfl le_rfl le_rfl le_rfl hd, budget_le .., bound, ?_⟩
  intro a R zs hz
  obtain ⟨len, rows⟩ := forest full ha ht pos hv hn hy hz
  exact ⟨len, from_input full pos hn hz,
    fun z h j => ⟨rows z h j, rows.strict z h j, rows_signed_iff.mp rows z h j⟩,
    fun h => LevelBits.suffixWidth_le_iff.mpr (rows _ (List.get_mem zs h)), rows.payload,
    fun D => rows.data D⟩

/-- Unconditional program bound with an actual producing path. Its
coefficient allowance grows linearly in the number of requests along
that path. The degree-eleven majorant covers the entire computation. -/
theorem recursive (full : LinearIndependent ℚ A.col)
    (ha : ∀ i j, Spine.Fits W (A i j)) (ht : ∀ i, Spine.Fits W (t i))
    (pos : 0 < Q) (hv : Spine.Fits V Q) (hn : 0 < n) :
    let l := 15*d+r
    let k := (Projector.step A Q n).cut.val
    let G := increment m l n W V (Forest.depth A Q n+1)
    let B := stepBits m l n W V
    let T := total m l n W V
    T ≤ 384 * (m+l+n+W+V+1)^11 ∧
    ∀ a R b, ∀ zs ∈ (Forest.program A t Q RecPlan.fair n a R b).support,
      rowWidth zs ≤ T ∧
      ∃ child ts, RecursiveWidth.Path n (b+Regime.logarithm n) (l+1) A t Q child ts ∧
        ts.length ≤ l-k ∧ Rows (ts.length*B) child ∧
        zs ∈ (Forest.forest A t Q RecPlan.fair n a R child).support ∧
        Rows (ts.length*B+G) zs ∧ ts.length*B+G ≤ T := by
  intro l k G B T
  refine ⟨total_le .., ?_⟩
  intro a R b zs hz
  obtain ⟨child, hc, hz'⟩ := (PMF.mem_support_bind_iff ..).mp hz
  obtain ⟨ts, path⟩ := RecursiveWidth.build_support_iff.mp hc
  obtain ⟨calls, input, output, le⟩ := path_roots full ha ht pos hv hn path hz'
  exact ⟨(rows_iff.mp output).trans le, child, ts, path, calls, input, hz', output, le⟩

/-- Rate zero for the actual-depth allowance, the search-independent
signed allowance, and the internally built program, respectively. -/
theorem rate_zero {M L N F S D C : Cost}
    (hm : HasRate M 0) (hl : HasRate L 0) (hn : HasRate N 0)
    (hf : HasRate F 0) (hs : HasRate S 0) (hd : HasRate D 0) (hc : HasRate C 0) :
    HasRate (fun i b => C i b + increment (M i b) (L i b) (N i b) (F i b) (S i b) (D i b)) 0 ∧
    HasRate (fun i b => C i b + budget (M i b) (L i b) (N i b) (F i b) (S i b) + 1) 0 ∧
    HasRate (fun i b => total (M i b) (L i b) (N i b) (F i b) (S i b) + 1) 0 :=
  ⟨hc.add (increment_rate hm hl hn hf hs hd), signed_rate hm hl hn hf hs hc,
    LinkRate.succ_rate le_rfl (total_rate hm hl hn hf hs)⟩

-- Executable choices, samplers, budgets and observers.
#print axioms Projector.step
#print axioms SeriesRows.prepare
#print axioms Front.matrixRoots
#print axioms Forest.forest
#print axioms Forest.program
#print axioms LevelBits.inputWidth
#print axioms ScalarBounds.ratBits
#print axioms FinishRate.rowWidth
#print axioms Child
#print axioms sampler
#print axioms width
#print axioms increment
#print axioms budget
#print axioms stepBits
#print axioms total
#print axioms rootCount
#print axioms fuelBits
#print axioms fuelCost
#print axioms resultBits
#print axioms AppendRoots.readback

-- Main theorems and the two consumers.
#print axioms release
#print axioms recursive
#print axioms rate_zero
#print axioms tape
#print axioms chain_step
#print axioms all_paths
#print axioms actual_rate
#print axioms program_rate
#print axioms execute
#print axioms original
#print axioms aux_execute
#print axioms readback_price
#print axioms Priced.linked
#print axioms Witness.three_more

end CVPRelease.RootDigits
