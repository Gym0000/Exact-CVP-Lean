import ExactCVP.ReleaseTableReader
import ExactCVP.ReleaseSharedStage

/-!
# One complete projection transition given the child rows

The true leaf width comes from the positive rational variance. The reference
tree takes its actual rationally constructed reader and no ideal sampling law.
The child's rows are reused throughout the parent forest.
-/
noncomputable section
namespace CVPRelease.Auxiliary
open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.Parameters CVP.FlagBasis CVP.ListCard
open GDD.Prob CVPBase RationalChart

variable {c : CVP.Parameters.Schedule} {p d m n i j k : ℕ} {s q : ℝ} {v : ℚ}

/-- A full prefix has exactly one possible suffix, including when the
target has a nonzero perpendicular component. -/
theorem terminal (A : Spec.Basis p (15*d+m)) (t : Fin p → ℚ)
    (hA : LinearIndependent ℚ A.col) [DiscreteTopology (CommonTable.P (columnMap A) k)]
    (hk : k ≤ 15*d+m) (stop : k = 15*d+m) (n i : ℕ) (s : ℝ) :
    TableReader.Complete A hk t hA [fun _ => 0] n i s := by
  have sub : Subsingleton (Vec (15*d+m-k)) := by
    rw [stop, Nat.sub_self]
    infer_instance
  have unique (x y : CommonTable.P (columnMap A) k) : x = y :=
    (suffix A hA hk).symm.injective (sub.elim _ _)
  refine ⟨fun x y _ => Fin.ext (by have := x.isLt; have := y.isLt; simp at *),?_⟩
  intro y
  have mem := Projected.A_nonempty (CommonTable.P (columnMap A) k)
    (-(flag (columnMap A) k)ᗮ.starProjection (euclideanEmbedding t)) (Pick.q s n i)
    (by positivity : 0 ≤ (n:ℝ)^3)
  obtain ⟨x,hx⟩ := mem
  exact ⟨fun _ => ⟨⟨0,Nat.zero_lt_succ 0⟩, unique _ _⟩, fun _ => unique x y ▸ hx⟩

theorem depth (ok : Regime.Valid c n) (hi : 1 ≤ i) (eq : j+1 = 24*ell n*i) :
    3 ≤ j := by
  have h := Nat.mul_le_mul_left (24*ell n) hi
  have := ok.log
  omega

theorem light (ok : Regime.Valid c n) (limit : j+1 ≤ maxDepth n)
    {M : ℝ} (low : 0 ≤ M) (h : M ≤ (2:ℝ)^(2+7*ell n*(n/ell n^3))) :
    2*(Front.groups j:ℝ)*M ≤ (2:ℝ)^padding n := by
  rw [Front.groups_eq,Nat.cast_pow,Nat.cast_ofNat]
  exact le_trans (by gcongr; norm_num) (ok.light limit h)

variable (A : Spec.Basis p (15*0+m)) (hk : k ≤ 15*0+m) (t : Fin p → ℚ)
    (hA : LinearIndependent ℚ A.col) [DiscreteTopology (CommonTable.P (columnMap A) k)]
    {Θ : Type} (env : PMF Θ) (bad : Set Θ) (rows : Θ → List (Vec (15*0+m-k)))

def law (v : ℚ) (q : ℝ) (n i j b : ℕ) (θ : Θ) : PMF (Finset (groupOf A)) :=
  let r := TableReader.prepare A hk t v n i (j+1) (rows θ)
  let loc := Front.coordinates hA
  let M := RationalReader.blanks 0 m
  Cover.tableLaw (loc.trans (Shear.e 0 m)) M loc (Shear.order 0 m) (euclideanEmbedding t)
    q n (Front.groups j) j (padding n) (r.read M) (Cover.repetitions (15*0+m) (padding n) b)

theorem project (ok : Regime.Valid c n) (hm : 15*0+m ≤ n)
    (proj : Next.ProjectionSpec (groupOf A) (columnMap A) s n i k)
    (hQ : (v:ℝ) = s^2) (eq : j+1 = 24*ell n*i) (hq : 0 < q)
    (scale : (Pick.N n:ℝ)^2*q ≤ s)
    (mass : RankGap.mass (groupOf A : Set (FixedMoves.Ambient p)) s ≤
      (2:ℝ)^(2+7*ell n*(n/ell n^3))) (b : ℕ)
    (correct : ∀ θ ∈ env.support, θ ∉ bad → TableReader.Complete A hk t hA (rows θ) n i s) :
    eventProb (Cold.extend env (law A hk t hA rows v q n i j b))
      {p | p.1 ∈ bad ∨ p.2 ≠ Projected.A (groupOf A) (-euclideanEmbedding t) q ((n:ℝ)^3)}
      ≤ eventProb env bad + 1/(2:ℝ)^b := by
  have lim := eq.trans_le proj.window.depth_le
  have bits := (Depth.depth_bits_mono lim).trans ok.bits
  have enough := light ok lim (RankGap.mass_pos (GaussianMass.finite_mass _ proj.positive)).le mass
  have bound : 2*(n:ℝ) ≤ Pick.N n := by exact_mod_cast Pick.two_mul_le_N n
  let M := RationalReader.blanks 0 m
  let loc := Front.coordinates hA
  let r := fun θ => TableReader.prepare A hk t v n i (j+1) (rows θ)
  refine SharedStage.project env bad (loc.trans (Shear.e 0 m)) M loc (Shear.order 0 m)
    (euclideanEmbedding t) (B:=fun θ => (r θ).count) (fun θ => (r θ).read M)
    (depth ok proj.window.index_pos eq) (Front.groups_eq j) bits hq bound scale enough hm b ?_
  intro θ hθ good
  exact TableReader.accuracy A hk t hA (rows θ) (Nat.zero_le _) ok.rank hm proj.positive
    hQ proj.window.index_pos eq (Nat.zero_le _) proj.cut_eq (correct θ hθ good) M

end CVPRelease.Auxiliary
