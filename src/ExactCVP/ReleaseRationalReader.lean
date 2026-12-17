import ExactCVP.ReleaseRationalChart
import ExactCVP.ReleaseRegime

/-!
# The shared reader is computed from one rational table

Only one width scan is needed. All binary shears have the same diagonal,
so a single zero matrix suffices even though the centers do vary with the
shear and the actual history. No real parameter is read by the program.
-/
namespace CVPRelease.RationalReader
open CVP CVP.FixedMoves CVP.BinaryFiber CVP.IntegerAveraging CVP.Parameters CVP.FlagBasis
open CVPBase RationalChart InnerProductSpace

def maximum : {l : ℕ} → (Fin l → ℕ) → ℕ
  | 0, _ => 0
  | _+1, f => max (f ⟨0,Nat.zero_lt_succ _⟩) (maximum fun i => f i.succ)

theorem le_maximum {l : ℕ} (f : Fin l → ℕ) (i : Fin l) : f i ≤ maximum f := by
  induction l with
  | zero => exact Fin.elim0 i
  | succ l ih =>
    rw [maximum]
    cases i using Fin.cases with
    | zero => exact le_max_left ..
    | succ i => exact (ih (fun j => f j.succ) i).trans (le_max_right ..)

variable {p d m k N J n a i j : ℕ} (A : Spec.Basis p (15*d+m)) (hk : k ≤ 15*d+m)

def blanks (d m : ℕ) : Maps (15*d) m := fun _ _ => (⟨0,Nat.zero_lt_succ 1⟩ : Fin 2)

def width (J : ℕ) (Q : ℚ) :=
  maximum fun l => ScalarBounds.ratBits (levelWidthSq A (blanks d m) J hk Q l)

theorem enough (M : Maps (15*d) m) (J : ℕ) (Q : ℚ) (l : Fin k) :
    ScalarBounds.ratBits (levelWidthSq A M J hk Q l) ≤ width A hk J Q := by
  have e : levelWidthSq A M J hk Q l = levelWidthSq A (blanks d m) J hk Q l := by
    rw [levelWidthSq_eq,levelWidthSq_eq,Shear.T_diag,Shear.T_diag]
  rw [e]
  exact le_maximum (fun r => ScalarBounds.ratBits (levelWidthSq A (blanks d m) J hk Q r)) l

variable (t : Fin p → ℚ) (rows : Fin N → Vec (15*d+m-k)) (fallback : Fin N)

def score (r : Fin N) : ℚ :=
  let x := suffixShift A k t (rows r)
  Exact.dot x x

def input (J : ℕ) (Q : ℚ) : Supply.Input d m k N where
  nonempty := Nat.zero_lt_of_lt fallback.isLt
  fallback := fallback
  suffix := rows
  score := score A t rows
  variance := Q
  widths M := levelWidthSq A M J hk Q
  center M r := levelCenter A M J hk t (rows r)

noncomputable section
variable (hA : LinearIndependent ℚ A.col) (cut : 15*d ≤ k)
    {s : ℝ} {Q : ℚ}

theorem score_eq (r : Fin N) :
    (score A t rows r:ℝ) =
      ‖-(flag (columnMap A) k)ᗮ.starProjection (euclideanEmbedding t) +
        (suffix A hA hk (rows r):Ambient p)‖^2 := by
  unfold score
  rw [Exact.dot_eq, ← inner_euclideanEmbedding,real_inner_self_eq_norm_sq,
    embed_suffixShift A hA hk t]

variable [DiscreteTopology (CommonTable.P (columnMap A) k)]

theorem geometry (hs : (Q:ℝ) = s^2) (ha : N ≤ 2^a)
    (table : Suffix.Enumerates (suffix A hA hk ∘ rows)
      (Projected.A (CommonTable.P (columnMap A) k)
        (-(flag (columnMap A) k)ᗮ.starProjection (euclideanEmbedding t)) s ((n:ℝ)^3))) :
    Supply.Geometry (columnMap A) (columnMap_injective A hA) hk (euclideanEmbedding t) cut
      (input A hk t rows fallback J Q) n a (width A hk J Q) J s := by
  refine ⟨ha,table,score_eq A hk t rows hA,hs,fun M l => enough A hk M J Q l,?_,?_⟩
  · exact fun M l => (levelChart_prefixWidth_sq A M J hA hk cut hs.symm l).symm
  · exact fun M r l z => (levelChart_prefixCenter A M J hA hk cut t (rows r) l z).symm

theorem q_eq (s : ℝ) (n i : ℕ) : Pick.q s n i = Slack.r s (24*ell n*i) := by
  rw [LeafWidth.slack_r_eq,Pick.q,Pick.N_eq,Nat.cast_pow,Nat.cast_ofNat]

variable
    {L : AddSubgroup (Ambient p)} [DiscreteTopology L] (b : L ≃+ Vec (15*d+m))

include cut in
theorem accurate (decode : ∀ z, (b.symm z:Ambient p) = Shear.evalInt (columnMap A) z)
    (hn : 4 ≤ n) (hm : 15*d+m ≤ n) (hs : 0 < s) (hQ : (Q:ℝ) = s^2)
    (hi : 1 ≤ i) (depth : j+1 = 24*ell n*i)
    (short : 15*d ≤ (ShortRank.gsPrefix (columnMap A) ((n:ℝ)*s)).val)
    (hcut : k = (ShortRank.gsPrefix (columnMap A) (Pick.r s n i)).val)
    (ha : N ≤ 2^a)
    (table : Suffix.Enumerates (suffix A hA hk ∘ rows)
      (Projected.A (CommonTable.P (columnMap A) k)
        (-(flag (columnMap A) k)ᗮ.starProjection (euclideanEmbedding t)) (Pick.q s n i) ((n:ℝ)^3))) :
    let V := Pick.qSq Q n i
    let I := input A hk t rows fallback (j+1) V
    let w := width A hk (j+1) V
    ∀ M, GDD.Prob.tvDist (TreeHit.leaf (b.trans (Shear.e d m)) M b (euclideanEmbedding t) hs (j+1))
      ((Poisson.uniform (Front.Bits (I.bits n a w))).map (I.reader n a w (j+1) M))
        ≤ Accuracy.error n := by
  intro V I w
  have e : Pick.q s n i = Slack.r s (j+1) := by rw [depth,q_eq]
  have r : Pick.r s n i = Slack.r s (j+1)/((2:ℝ)^ell n)^4 := by
    rw [Pick.r,e,Pick.N_eq,Nat.cast_pow,Nat.cast_ofNat]
  have g := geometry (J:=j+1) A hk t rows fallback hA cut (Pick.cast_qSq hQ n i) ha table
  rw [e] at g
  rw [r] at hcut
  exact Supply.supply (columnMap A) (columnMap_injective A hA) hk b (euclideanEmbedding t)
    cut decode I hn hm hs hi depth short hcut g

end
end CVPRelease.RationalReader
