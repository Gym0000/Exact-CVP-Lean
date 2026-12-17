import ExactCVP.ReleaseRationalReader

/-!
# A finite mark reader from the actual list of suffix rows

The selected list determines the number of fresh bits. This dependency is
part of the kernel. There is no requirement that different random tables
have the same reader size. Empty data are explicit and produce a dummy
mark without using randomness.
-/
namespace CVPRelease.TableReader
open CVP CVP.FixedMoves CVP.BinaryFiber CVP.IntegerAveraging CVP.Parameters CVP.FlagBasis
open CVPBase RationalChart InnerProductSpace GDD.Prob

structure Reader (d m : ℕ) where
  count : ℕ
  read : Front.Sampler d m (15*d+m) count

variable {p d m k n i j : ℕ} (A : Spec.Basis p (15*d+m)) (hk : k ≤ 15*d+m)
    (t : Fin p → ℚ)

def prepare (Q : ℚ) (n i J : ℕ) (xs : List (Vec (15*d+m-k))) : Reader d m :=
  if pos : 0 < xs.length then
    let V := Pick.qSq Q n i
    let I := RationalReader.input A hk t xs.get ⟨0,pos⟩ J V
    let w := RationalReader.width A hk J V
    let a := ScalarBounds.bits xs.length
    ⟨I.bits n a w,I.reader n a w J⟩
  else
    ⟨0, fun _ _ _ => 0⟩

theorem empty (Q : ℚ) (n i J : ℕ) :
    (prepare A hk t Q n i J []).count = 0 ∧
      ∀ M x, (prepare A hk t Q n i J []).read M x = 0 := ⟨rfl,fun _ _ => rfl⟩

noncomputable section
variable (hA : LinearIndependent ℚ A.col) [DiscreteTopology (CommonTable.P (columnMap A) k)]
    (xs : List (Vec (15*d+m-k))) {s : ℝ} {Q : ℚ}

def Complete (n i : ℕ) (s : ℝ) : Prop :=
  Suffix.Enumerates (suffix A hA hk ∘ xs.get)
    (Projected.A (CommonTable.P (columnMap A) k)
      (-(flag (columnMap A) k)ᗮ.starProjection (euclideanEmbedding t)) (Pick.q s n i) ((n:ℝ)^3))

theorem nonempty (complete : Complete A hk t hA xs n i s) : 0 < xs.length := by
  obtain ⟨y,hy⟩ := Projected.A_nonempty (CommonTable.P (columnMap A) k)
    (-(flag (columnMap A) k)ᗮ.starProjection (euclideanEmbedding t))
    (Pick.q s n i) (by positivity : 0 ≤ (n:ℝ)^3)
  obtain ⟨r,_⟩ := (complete.mem_iff y).mp hy
  exact Nat.zero_lt_of_lt r.isLt

theorem accuracy (cut : 15*d ≤ k) (hn : 4 ≤ n) (hm : 15*d+m ≤ n)
    (hs : 0 < s) (hQ : (Q:ℝ) = s^2)
    (hi : 1 ≤ i) (depth : j+1 = 24*ell n*i)
    (short : 15*d ≤ (ShortRank.gsPrefix (columnMap A) ((n:ℝ)*s)).val)
    (hcut : k = (ShortRank.gsPrefix (columnMap A) (Pick.r s n i)).val)
    (complete : Complete A hk t hA xs n i s) :
    let b := Front.coordinates hA
    let r := prepare A hk t Q n i (j+1) xs
    ∀ M, tvDist (TreeHit.leaf (b.trans (Shear.e d m)) M b (euclideanEmbedding t) hs (j+1))
      ((Poisson.uniform (Front.Bits r.count)).map (r.read M)) ≤ Accuracy.error n := by
  have pos := nonempty A hk t hA xs complete
  have decode (z) : ((Front.coordinates hA).symm z : Ambient p) = Shear.evalInt (columnMap A) z :=
    (Front.coordinates_point hA z).trans (evalInt_point A z).symm
  have ha : xs.length ≤ 2 ^ ScalarBounds.bits xs.length := by
    rw [ScalarBounds.bits_eq_size]
    exact (Nat.size_le.mp le_rfl).le
  intro b r
  unfold r prepare
  rw [dite_eq_left pos]
  exact RationalReader.accurate A hk t xs.get ⟨0,pos⟩ hA cut b decode
    hn hm hs hQ hi depth short hcut ha complete

theorem precise (cut : 15*d ≤ k) (hn : 4 ≤ n) (hm : 15*d+m ≤ n)
    (hs : 0 < s) (hQ : (Q:ℝ) = s^2)
    (hi : 1 ≤ i) (depth : j+1 = 24*ell n*i)
    (short : 15*d ≤ (ShortRank.gsPrefix (columnMap A) ((n:ℝ)*s)).val)
    (hcut : k = (ShortRank.gsPrefix (columnMap A) (Pick.r s n i)).val)
    (complete : Complete A hk t hA xs n i s) :
    Front.Precise (Front.layout hA (Shear.order d m)) (Front.coordinates hA) (Front.target t)
      (prepare A hk t Q n i (j+1) xs).read hs j (padding n) := by
  intro M _
  have h := accuracy A hk t hA xs cut hn hm hs hQ hi depth short hcut complete M
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans
    ((Accuracy.finite hn hm d).trans ?_)
  exact div_le_div_of_nonneg_right (div_le_self (by norm_num)
    (one_le_pow₀ (by norm_num))) (by norm_num)

end
end CVPRelease.TableReader
