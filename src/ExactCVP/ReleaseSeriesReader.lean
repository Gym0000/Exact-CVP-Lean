import ExactCVP.ReleaseIntegerTable
import ExactCVP.ReleaseTableReader

/-!
# Integer-series leaf on the same finite chart

The finite distribution is allowed to change when the integer thresholds
change. We bound it directly against the same ideal conditional kernel.
-/
namespace CVPRelease.SeriesReader
open CVP CVP.IntegerAveraging CVP.BinaryFiber CVP.Parameters CVP.ParityMass CVP.FlagBasis
open GDD.Prob GDD.Sampling GPVChart ShortRank ChartBasis InnerProductSpace
open Scalar (Tape)

variable {N m d n w a k J j i : ℕ}

def indexed (t : Suffix.Table N) (fallback : Fin N) (w p : ℕ) (width : Fin k → ℚ)
    (center : Fin N → Fin k → Reverse.State k → ℚ)
    (output : Fin N → Reverse.State k → Vec m) :
    Tape (IntegerTable.bits t k w p) → Vec m :=
  IntegerTable.program t fallback id w p width center (fun y => output y.1 y.2)

def reader (I : Supply.Input d m k N) (n a w J : ℕ) : TableReader.Reader d m :=
  let p := Nat.pow n 3
  let tab := IntegerTable.build I.score I.nonempty I.variance (a+p+3)
  ⟨IntegerTable.bits tab k w p, fun M =>
    indexed tab I.fallback w p (I.widths M) (I.center M)
      (ShearedLeaf.reconstruct M J I.suffix)⟩

theorem reader_bits (I : Supply.Input d m k N) (n a w J : ℕ) (ha : N ≤ 2^a)
    (hv : 0 < I.variance) :
    (reader I n a w J).count ≤ (n^3+2)*(2*a+n^3+3)+k*ScalarBounds.tapeBound w (n^3) :=
  IntegerTable.bits_bound I.score I.nonempty I.variance hv ha k w _

noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K P L : AddSubgroup E} {S : Submodule ℝ E} [DiscreteTopology P] [DiscreteTopology L]
    {s : ℝ}

theorem transfer {r : ℕ} (W : AddSubgroup L) (b : L ≃+ Vec r) (t : E)
    (eq : K = W.map L.subtype) (chart : Chart.Data K P S k)
    (hs : 0 < s) (hspan : Submodule.span ℝ (RankGap.slice K S : Set E) = S)
    (hfin : Module.finrank ℝ S = k) (hn : 4 ≤ n) (hr : Discrete.rank P ≤ n) (hd : k ≤ n)
    (hwide : prefixMax chart * (n:ℝ)^2 ≤ s)
    {f : Fin N → P} {v : Fin N → ℚ} {Q : ℚ}
    (hN : 0 < N) (ha : N ≤ 2^a)
    (he : Suffix.Enumerates f (Projected.A P (-Sᗮ.starProjection t) s ((n:ℝ)^3)))
    (score : ∀ i, (v i:ℝ) = ‖-Sᗮ.starProjection t + (f i:E)‖^2)
    (sq : (Q:ℝ) = s^2) (fallback : Fin N)
    {width : Fin k → ℚ} (sizes : ∀ i, ScalarBounds.ratBits (width i) ≤ w)
    (widths : ∀ i, (width i:ℝ) = prefixWidth chart s i ^ 2)
    (center : Fin N → Fin k → Reverse.State k → ℚ)
    (centers : ∀ i j z, (center i j z:ℝ) = prefixCenter chart t (f i) j z)
    (output : Fin N → Reverse.State k → Vec r)
    (compute : ∀ i z, (b.symm (output i z):E) = (chart.split (f i,z):E)) :
    let tab := IntegerTable.build v hN Q (a+n^3+3)
    let sample := indexed tab fallback w (n^3) width center output
    tvDist (Normal.mark W b t hs)
      ((Poisson.uniform (Tape (IntegerTable.bits tab k w (n^3)))).map sample) ≤ Accuracy.error n := by
  subst K
  intro tab sample
  have hx (l z) : output l z = Chart.lift W b chart (f l,z) := by
    apply b.symm.injective
    apply Subtype.ext
    rw [Chart.lift, Normal.decode_coeff]
    exact compute l z
  have hq : 0 < Q := by exact_mod_cast (sq.symm ▸ (sq_pos_of_pos hs) : (0:ℝ) < Q)
  have pos (l : Fin k) : 0 < width l := by
    have h := prefixWidth_pos chart hspan hfin hn hwide l
    exact_mod_cast ((widths l).symm ▸ sq_pos_of_pos h : (0:ℝ) < width l)
  let C := Real.exp (Real.pi * offset P (-Sᗮ.starProjection t) / s^2)
  have hw (l : Fin N) : (Chart.weights P S t hs).w (f l) = C * Suffix.weight Q (v l) := by
    simp only [Chart.weights, Projected.w, energy_scale, RankGap.weight, Suffix.weight, sq, score, C]
  let R := chartLaw chart hspan hfin t hn hd hwide
  let ext := Function.extend f center 0
  have hist (y) (hy : y ∈ Projected.A P (-Sᗮ.starProjection t) s ((n:ℝ)^3)) :
      R.draw y = reversePMF 0 k (Reverse.idealKernel width (ext y) pos) := by
    obtain ⟨l,rfl⟩ := (he.mem_iff y).mp hy
    rw [show ext (f l) = center l from he.injective.extend_apply ..]
    exact IndexedLeaf.reverse_eq W t chart hspan hfin hn hd hwide pos widths _ _ (centers l)
  have hsample : sample = IntegerTable.program tab fallback f w (n^3) width ext (Chart.lift W b chart) := by
    funext x
    simp only [sample,indexed,IntegerTable.program,IntegerTable.onTape,Suffix.draw,
      id_eq,ext,he.injective.extend_apply,hx]
  rw [hsample,tvDist_comm]
  have tail := Projected.omitted_fraction_cubic P (-Sᗮ.starProjection t) hs hn hr
  exact (IntegerTable.tv W b t chart R hs (chartLaw_f chart hspan hfin t hn hd hwide)
    hN he (Real.exp_pos _) hw hq ha (show 1 ≤ n^3 from Nat.one_le_pow _ _ (by omega))
    fallback tail pos sizes ext hist).trans (Accuracy.scalar hd le_rfl)

variable (B : (Fin (15*d+m) → ℝ) →ₗ[ℝ] E) (hB : Function.Injective B) (hk : k ≤ 15*d+m)
    (b : L ≃+ Vec (15*d+m)) (t : E) (cut : 15*d ≤ k)
    [DiscreteTopology (CommonTable.P B k)]

theorem all_keys (I : Supply.Input d m k N) (hn : 4 ≤ n) (hm : 15*d+m ≤ n)
    (decode : ∀ z, (b.symm z:E) = Shear.evalInt B z)
    (hs : 0 < s) (hi : 1 ≤ i) (depth : j+1 = 24*ell n*i)
    (short : 15*d ≤ (gsPrefix B ((n:ℝ)*s)).val)
    (hcut : k = (gsPrefix B (Slack.r s (j+1)/((2:ℝ)^ell n)^4)).val)
    (data : Supply.Geometry B hB hk t cut I n a w (j+1) (Slack.r s (j+1))) :
    let R := reader I n a w (j+1)
    ∀ M, tvDist (TreeHit.leaf (b.trans (Shear.e d m)) M b t hs (j+1))
      ((Poisson.uniform (Front.Bits R.count)).map (R.read M)) ≤ Accuracy.error n := by
  intro R M
  let tab := IntegerTable.build I.score I.nonempty I.variance (a+n^3+3)
  let out := ShearedLeaf.reconstruct M (j+1) I.suffix
  have np : 0 < n := by omega
  let _ := discrete_of_basis (Shear.latticeGroup B) B hB (Shear.coe_latticeGroup B)
  have hr : Discrete.rank (CommonTable.P B k) ≤ n := by
    rw [CommonTable.P,rank_projected_flag _ B hB (Shear.coe_latticeGroup B) hk]
    omega
  have wide (l : Fin (15*d+m)) (hl : l.val < k) :
      ‖gramSchmidt ℝ (column (transform B (Shear.T M (j+1)))) l‖ ≤
      Slack.r s (j+1)/(n:ℝ)^2 := by
    rw [depth,LeafWidth.slack_r_eq] at hcut ⊢
    exact LeafWidth.leaf_gs_le B M np (ell_pos np) (Light.two_mul_le_pow_ell n) hi hs short l
      (hl.trans_eq hcut)
  have hh := ShearedLeaf.width_bound B hB hk M (j+1) cut (Slack.r_pos hs _) hn wide
  have eq := Shear.latticeGroup_eq_level_of_coords B M (j+1) L b decode
  have result := transfer (n:=n) (a:=a) (w:=w) _ b t eq (shearedData B hB hk M (j+1) cut) (Slack.r_pos hs _)
    (ShearedLeaf.span B M (j+1)) (finrank_flag B hB hk) hn hr (hk.trans hm) hh
    I.nonempty data.count data.table data.scores data.variance I.fallback (data.sizes M)
    (data.widths M) (I.center M) (data.centers M) out
    (ShearedLeaf.reconstruct_eq B hB hk M (j+1) cut b decode I.suffix)
  exact result

end
end CVPRelease.SeriesReader
