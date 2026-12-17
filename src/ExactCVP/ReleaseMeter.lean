import ExactCVP.ReleaseTilePrice

/-!
# A count-only cutoff for the dense branch

The test knows only the two scheduled integers, rank and table/counter
sizes. In particular it never reads a solver's analysis time function,
a hidden big-O constant, a real exponent, or the width of a shortest answer.
-/
namespace CVPRelease.Meter
open CVP CVP.Parameters CVP.Recombination Truncate TilePrice

def tile (c : Schedule) (n : ℕ) : ℕ :=
  Nat.pow 2 (3 * block n - block n / c.h)

def limit (c : Schedule) (n : ℕ) : ℕ := 512 * Nat.pow 2 (n-hot c n)

def admitPairs (c : Schedule) (n u v pairs : ℕ) : Bool :=
  decide (u+v+pairs ≤ limit c n)

def accept (c : Schedule) (n u v pairs tasks : ℕ) : Bool :=
  if admitPairs c n u v pairs then
    decide (tile c n * tasks ≤ limit c n - (u+v+pairs))
  else false

theorem accept_iff (c : Schedule) (n u v pairs tasks : ℕ) :
    accept c n u v pairs tasks = true ↔ u+v+pairs+tile c n * tasks ≤ limit c n := by
  simp only [accept,admitPairs,decide_eq_true_eq]
  split <;> simp <;> omega

theorem limit_eq (c : Schedule) (n : ℕ) :
    limit c n = 16 * denseBudget c 2 n := by
  unfold limit denseBudget
  rw [← Nat.mul_assoc]

theorem tile_bounds (c : Schedule) (n : ℕ) (hh : 0 < c.h) :
    ((2^block n:ℕ):ℝ)^((3:ℝ)-theta c) ≤ (tile c n : ℝ) ∧
    (tile c n : ℝ) ≤ 2 * ((2^block n:ℕ):ℝ)^((3:ℝ)-theta c) := by
  let m := block n
  have le : m / c.h ≤ 3*m := by have := Nat.div_le_self m c.h; omega
  have hp : (0:ℝ) < c.h := by exact_mod_cast hh
  have lo : ((m/c.h:ℕ):ℝ) ≤ (m:ℝ) / c.h :=
    (le_div_iff₀ hp).mpr (by exact_mod_cast Nat.div_mul_le_self m c.h)
  have hi : (m:ℝ) / c.h < ((m/c.h:ℕ):ℝ)+1 := by
    rw [div_lt_iff₀ hp, add_mul, one_mul]
    exact_mod_cast Nat.lt_div_mul_add (a:=m) hh
  have price_eq : ((2^m:ℕ):ℝ)^((3:ℝ)-theta c) =
      expTwo (3*(m:ℝ) - (m:ℝ)/c.h) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    unfold theta expTwo
    congr 1
    ring
  change ((2^m:ℕ):ℝ)^((3:ℝ)-theta c) ≤ (↑(2^(3*m-m/c.h):ℕ):ℝ) ∧
    (↑(2^(3*m-m/c.h):ℕ):ℝ) ≤ 2 * ((2^m:ℕ):ℝ)^((3:ℝ)-theta c)
  rw [price_eq,Nat.cast_pow,Nat.cast_ofNat,← expTwo_nat, Nat.cast_sub le, Nat.cast_mul,
    Nat.cast_ofNat]
  refine ⟨expTwo_le (by linarith), ?_⟩
  have twice (x : ℝ) : 2 * expTwo x = expTwo (1+x) := by
    rw [expTwo_add]
    simp [expTwo]
  rw [twice]
  exact expTwo_le (by linarith)


open CVP.SameCode CVP.MoveGeometry CVP.Sumset CVP.CompatibleBuckets Finset
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
    {L : AddSubgroup E} {U V S : Finset E} {p u v y : E} {D a ρ δ scale : ℝ}
    {c : Schedule} {n w : ℕ} {Z₀ : LinftySVP.Algorithm.Program}

noncomputable def blocks (coord : L ≃+ (Fin n → ℤ)) (U V : Finset E)
    (φ : Draw (Nat.log 2 #U) n) :=
  ∑ i ∈ selected L coord U φ, triples L U (2^block n) #V i

theorem threshold_iff (c : Schedule) (coord : L ≃+ (Fin n → ℤ)) (u : E)
    (U V : Finset E) (φ : Draw (Nat.log 2 #U) n) :
    accept c n #U #V (pairCount coord u U φ) (blocks coord U V φ) = true ↔
      drawPrice coord u U V (#U+#V) 1 (tile c n) φ ≤ 16*denseBudget c 2 n := by
  rw [accept_iff, limit_eq, drawPrice, priceOfCounts, one_mul]
  rfl

theorem measured (sched : Fits c ρ δ) (B : (Fin n → ℤ) →+ E) (hB : B.range = L)
    (coord : L ≃+ (Fin n → ℤ)) (e : Endpoints L U V D a)
    (hu : ParityTable L u U) (hv : ParityTable L v V) (hp : p ∈ U)
    (cell : ∀ x ∈ U, Cell L 3 x) (short : ShortCover L a (2^hot c n) S) (ha : 0 ≤ a)
    (len : #U ≤ 2^Parameters.limit n) (len' : #V ≤ 2^Parameters.limit n)
    (dense : 2^n < #U * #V * 2^hot c n)
    (side : (perimeter U : ℝ) * #V ≤ 2 * (3 : ℝ)^((n : ℝ)/2) * (2 : ℝ)^hot c n * #U)
    (hy : y ∈ V) (best : ‖p + y‖ ^ 2 ≤ D)
    (edge : E → E → ℤ) (pos : 0 < scale) (exactEdges : ExactEdges L U V edge scale)
    (hw : EligibleWidth L U V edge w)
    {T : ℕ → ℕ} {K : ℕ} (calls : Signed.Calls Z₀ T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ)) :
    let cap := denseBudget c 2 n
    let cost := drawPrice (k:=Nat.log 2 #U) coord u U V (#U+#V) 1 (tile c n)
    let attempt := selectedKernel (k:=Nat.log 2 #U) Z₀ T (Nat.two_pow_pos (block n))
      hu hv ⟨y,hy⟩ edge coord
    7/24 ≤ ((answerLaw cap cost attempt (fun _ => Report.answer)).toOuterMeasure
        (answered (nearest L (u+v)))).toReal ∧
      ∀ φ r, some (φ,r) ∈ (cut cap cost attempt).support →
        accept c n #U #V (pairCount coord u U φ) (blocks coord U V φ) = true ∧
        #U + #V + pairCount coord u U φ + r.time ≤
          (1+denseCoefficient K w n) * limit c n := by
  intro cap cost attempt
  obtain ⟨lower,upper⟩ := tile_bounds c n (by have := sched.hmin; omega)
  have pay : (tile c n : ℝ) ≤ ((2:ℕ):ℝ) * ((2^block n:ℕ):ℝ)^((3:ℝ)-theta c) := by
    simpa only [Nat.cast_ofNat] using upper
  have account := dense_accounting sched B hB coord e hu hv hp cell short ha len len' dense
    side le_rfl (fixed:=#U+#V) (pairFee:=1) (by omega) (by decide) pay cost (fun _ => le_rfl)
  refine ⟨account.answers attempt (fun _ => Report.answer) _ ?_, ?_⟩
  · exact selectedKernel_hit _ hu hv ⟨y,hy⟩ edge coord calls e hp hy best pos exactEdges
  · intro φ r hr
    obtain ⟨le,mem⟩ := (mem_cut_iff cap cost attempt φ r).mp hr
    have ok := (threshold_iff c coord u U V φ).mpr le
    refine ⟨ok,?_⟩
    have sizes := (accept_iff ..).mp ok
    obtain ⟨price, fees⟩ := denseFee_spec hu hv ⟨y,hy⟩ coord sched hw rate
    have fee : denseFee T w n ≤ denseCoefficient K w n * tile c n := by
      exact_mod_cast price.trans (mul_le_mul_of_nonneg_left lower
        (Nat.cast_nonneg (denseCoefficient K w n)))
    have actual : r.time ≤ denseFee T w n * blocks coord U V φ :=
      selectedKernel_time _ hu hv ⟨y,hy⟩ edge coord calls φ (fees φ) r mem
    have charged := actual.trans (Nat.mul_le_mul_right _ fee)
    rw [Nat.mul_assoc] at charged
    have term := charged.trans (Nat.mul_le_mul_left _ (show tile c n * blocks coord U V φ ≤
      limit c n by omega))
    rw [Nat.add_mul,one_mul]
    omega

end CVPRelease.Meter
