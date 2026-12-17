import ExactCVP.ReleaseRecPlan

/-! # One level of the integer-series projected table constructor -/
noncomputable section
namespace CVPRelease.RecPlan
open CVP CVP.IntegerAveraging CVP.Parameters CVP.ListCard GDD.Prob
open CVPBase RationalChart

variable {p m n b : ℕ} {c : CVP.Parameters.Schedule} {q : ℝ} {target v : ℚ}

def Exact (A : Spec.Basis p m) (t : Fin p → ℚ) (v : ℚ) (n : ℕ) :=
  let z := Projector.step A v n
  CorrectRows.Good (Projector.image A z.cut.val) (projectOff A z.cut.val t)
    n (Pick.q (Real.sqrt v) n z.index)

theorem terminal (A : Spec.Basis p m) (t : Fin p → ℚ) (v : ℚ) (n : ℕ)
    (full : LinearIndependent ℚ A.col) (stop : (Projector.step A v n).cut.val = m) :
    Exact A t v n [fun _ => 0] := by
  let k := (Projector.step A v n).cut.val
  have sub : Subsingleton (Vec (m-k)) := by rw [show k = m from stop,Nat.sub_self]; infer_instance
  let P := Projector.image A k
  let hP := Projector.image_independent A full k
  let e := (Front.coordinates hP).symm
  have unique (x y : groupOf P) : x = y := e.symm.injective (sub.elim _ _)
  unfold Exact
  apply (CorrectRows.original _ _ hP _ _ _).mp
  constructor
  · intro x y _
    apply Fin.ext
    have hx : x.val < 1 := x.isLt
    have hy : y.val < 1 := y.isLt
    omega
  · intro y
    have h := Projected.A_nonempty (groupOf P) (-euclideanEmbedding (projectOff A k t))
      (Pick.q (Real.sqrt v) n (Projector.step A v n).index)
      (by positivity : 0 ≤ (n:ℝ)^3)
    obtain ⟨x,hx⟩ := h
    exact ⟨fun _ => ⟨⟨0,Nat.zero_lt_succ 0⟩, unique _ _⟩, fun _ => unique x y ▸ hx⟩

theorem order (n : ℕ) {i : ℕ} (hn : 0 < n) (hi : 1 ≤ i) :
    24 * Regime.logarithm n * i - 1 + 1 = 24 * ell n * i := by
  rw [Regime.logarithm_eq]
  exact Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos (by decide) (ell_pos hn)) hi)

theorem layer (A : Spec.Basis p m) (t : Fin p → ℚ)
    (ok : Regime.Valid c n) (ready : Projector.Ready A n) (hv : 0 < v)
    (hq : 0 < q) (ht : (target:ℝ) = q^2)
    (scale : (Pick.N n:ℝ)^2*q ≤ Real.sqrt v)
    (mass : RankGap.mass (groupOf A : Set (FixedMoves.Ambient p)) (Real.sqrt v) ≤
      (2:ℝ)^(2+7*ell n*(n/ell n^3))) (b : ℕ)
    {xs : List (Vec (m-(Projector.step A v n).cut.val))} (good : Exact A t v n xs) :
    eventProb (emit fair A t v target n b xs) {ys | CorrectRows.Good A t n q ys}ᶜ ≤
      1/(2:ℝ)^b := by
  let z := Projector.step A v n
  let j := 24 * Regime.logarithm n * z.index - 1
  let reader := AuxReader.erase p m A z.cut.val (Nat.le_of_lt_succ z.cut.isLt)
    t v n z.index (j+1) xs
  let ord := TableRows.standardOrder m
  let M := RationalReader.blanks 0 m
  have hn : 0 < n := (by decide : 0 < 4).trans_le ok.rank
  have H := (ready.step t hn hv).projection
  have depth : j+1 = 24 * ell n * z.index := order n hn H.window.index_pos
  have lim := depth.trans_le H.window.depth_le
  have bits := (Depth.depth_bits_mono lim).trans ok.bits
  have enough := Auxiliary.light ok lim (RankGap.mass_pos
    (GaussianMass.finite_mass _ H.positive)).le mass
  have bound : 2*(n:ℝ) ≤ Pick.N n := by exact_mod_cast Pick.two_mul_le_N n
  have err := AuxReader.accuracy A H.le_cols t xs ready.independent
    (Front.layout ready.independent ord) M ok.rank ready.budget H.positive
    (Real.sq_sqrt (Rat.cast_nonneg.mpr hv.le)).symm H.window.index_pos depth H.cut_eq good
  have prec := (mul_le_mul_of_nonneg_left err
    (Nat.cast_nonneg (α:=ℝ) (Front.arrivals m 0 (padding n)))).trans (Accuracy.finite ok.rank ready.budget 0)
  rw [show Front.arrivals m 0 (padding n) = (2:ℕ)^(m+4*padding n) by rw [Front.arrivals,Nat.sub_zero]; rfl] at prec
  have success := TableRows.rows_success ready.independent t n ord j (padding n) reader.sample ht M
    (Auxiliary.depth ok H.window.index_pos depth) bits hq ok.rank bound scale enough prec b
  rw [eventProb_compl]
  apply sub_le_comm.mp
  unfold emit
  dsimp only
  rw [Regime.pad_eq, PMF.monad_map_eq_map, eventProb_map]
  refine success.trans (eventProb_mono _ ?_)
  intro x hx
  exact (CorrectRows.original A t ready.independent n q _).mp ⟨hx.1,hx.2⟩

end CVPRelease.RecPlan
