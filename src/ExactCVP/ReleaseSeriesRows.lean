import ExactCVP.ReleaseSeriesReader
import ExactCVP.ReleaseProjector

/-!
# Preparing the integer-series sampler from the list returned by a child

The score, shear-dependent center and one common width scan all use rational
data. The cardinality is read off the resulting list after construction.
The sampler is total on an empty or erroneous child table as well.
-/
namespace CVPRelease.SeriesRows
open CVP CVP.BinaryFiber CVP.FixedMoves CVP.IntegerAveraging CVP.Parameters CVP.FlagBasis
open CVP.ListCard GDD.Prob InnerProductSpace CVPBase RationalChart

variable {p d m k n i j J : ℕ} (A : Spec.Basis p (15*d+m)) (hk : k ≤ 15*d+m) (t : Fin p → ℚ)

def prepare (Q : ℚ) (n i J : ℕ) (xs : List (Vec (15*d+m-k))) : TableReader.Reader d m :=
  if pos : 0 < xs.length then
    let V := Pick.qSq Q n i
    let I := RationalReader.input A hk t xs.get ⟨0,pos⟩ J V
    SeriesReader.reader I n (ScalarBounds.bits xs.length) (RationalReader.width A hk J V) J
  else ⟨0,fun _ _ _ => 0⟩

theorem empty (Q : ℚ) (n i J : ℕ) :
    (prepare A hk t Q n i J []).count = 0 ∧
      ∀ M x, (prepare A hk t Q n i J []).read M x = 0 := ⟨rfl,fun _ _ => rfl⟩

theorem count (Q : ℚ) (n i J : ℕ) (xs : List (Vec (15*d+m-k))) (hq : 0 < Q) :
    let w := RationalReader.width A hk J (Pick.qSq Q n i)
    (prepare A hk t Q n i J xs).count ≤
      (n^3+2)*(2*ScalarBounds.bits xs.length + n^3+3)+k*ScalarBounds.tapeBound w (n^3) := by
  intro w
  have hu : xs.length ≤ 2^ScalarBounds.bits xs.length := by
    rw [ScalarBounds.bits_eq_size]
    exact (Nat.size_le.mp le_rfl).le
  have hp := Real.sqrt_pos.mpr (Rat.cast_pos.mpr hq : (0:ℝ) < Q)
  have hv : 0 < Pick.qSq Q n i := by
    rw [← Rat.cast_pos (K:=ℝ),Pick.cast_qSq (Real.sq_sqrt (Rat.cast_nonneg.mpr hq.le)).symm]
    exact sq_pos_of_pos (Pick.q_pos hp _ _)
  unfold prepare
  split
  · rename_i pos
    exact SeriesReader.reader_bits (RationalReader.input A hk t xs.get ⟨0,pos⟩ J (Pick.qSq Q n i))
      n _ w J hu hv
  · exact Nat.zero_le _

noncomputable section
variable (hA : LinearIndependent ℚ A.col) [DiscreteTopology (CommonTable.P (columnMap A) k)]
    (xs : List (Vec (15*d+m-k))) {s : ℝ} {Q : ℚ}

theorem accuracy (cut : 15*d ≤ k) (hn : 4 ≤ n) (hm : 15*d+m ≤ n)
    (hs : 0 < s) (hQ : (Q:ℝ) = s^2)
    (hi : 1 ≤ i) (depth : j+1 = 24*ell n*i)
    (short : 15*d ≤ (ShortRank.gsPrefix (columnMap A) ((n:ℝ)*s)).val)
    (hcut : k = (ShortRank.gsPrefix (columnMap A) (Pick.r s n i)).val)
    (complete : TableReader.Complete A hk t hA xs n i s) :
    let b := Front.coordinates hA
    let r := prepare A hk t Q n i (j+1) xs
    ∀ M, tvDist (TreeHit.leaf (b.trans (Shear.e d m)) M b (euclideanEmbedding t) hs (j+1))
      ((Poisson.uniform (Front.Bits r.count)).map (r.read M)) ≤ Accuracy.error n := by
  have pos := TableReader.nonempty A hk t hA xs complete
  have decode (z) : ((Front.coordinates hA).symm z : Ambient p) = Shear.evalInt (columnMap A) z :=
    (Front.coordinates_point hA z).trans (evalInt_point A z).symm
  have ha : xs.length ≤ 2 ^ ScalarBounds.bits xs.length := by
    rw [ScalarBounds.bits_eq_size]
    exact (Nat.size_le.mp le_rfl).le
  have e : Pick.q s n i = Slack.r s (j+1) := by rw [depth,Pick.q_eq_slack]
  have r : Pick.r s n i = Slack.r s (j+1)/((2:ℝ)^ell n)^4 := by
    rw [Pick.r,e,Pick.N_eq,Nat.cast_pow,Nat.cast_ofNat]
  have g := RationalReader.geometry (J:=j+1) A hk t xs.get ⟨0,pos⟩ hA cut (Pick.cast_qSq hQ n i)
    ha complete
  rw [e] at g
  rw [r] at hcut
  intro b reader
  unfold reader prepare
  rw [dite_eq_left pos]
  exact SeriesReader.all_keys _ _ _ b _ cut _ hn hm decode hs hi depth short hcut g

theorem precise (cut : 15*d ≤ k) (hn : 4 ≤ n) (hm : 15*d+m ≤ n)
    (hs : 0 < s) (hQ : (Q:ℝ) = s^2)
    (hi : 1 ≤ i) (depth : j+1 = 24*ell n*i)
    (short : 15*d ≤ (ShortRank.gsPrefix (columnMap A) ((n:ℝ)*s)).val)
    (hcut : k = (ShortRank.gsPrefix (columnMap A) (Pick.r s n i)).val)
    (complete : TableReader.Complete A hk t hA xs n i s) :
    Front.Precise (Front.layout hA (Shear.order d m)) (Front.coordinates hA) (Front.target t)
      (prepare A hk t Q n i (j+1) xs).read hs j (padding n) := by
  intro M _
  have h := accuracy A hk t hA xs cut hn hm hs hQ hi depth short hcut complete M
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans
    ((Accuracy.finite hn hm d).trans ?_)
  exact div_le_div_of_nonneg_right (div_le_self (by norm_num)
    (one_le_pow₀ (by norm_num))) (by norm_num)

end
end CVPRelease.SeriesRows
