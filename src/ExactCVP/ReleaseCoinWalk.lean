import ExactCVP.ReleaseCoinScore

/-!
Integer grid endpoints. The fine denominator is constructed by doubling and
retained throughout the walk. Reading the left endpoint directly avoids
reducing a fraction and then recovering its unreduced numerator.
-/

namespace CVPRelease.Coin
open GDD.Alg.Exact GDD.Alg.Exact.Numeric G2.CVPBridge

/-- The powers of two in value specifications are computed by this loop. -/
theorem finePower_spec (h : ℕ) :
    (Trace.doubleLoop (h+2)).out = 2^(h+2) ∧
    (Trace.doubleLoop (h+2)).out.size = h+3 ∧
    Fits (Trace.doubleLoop (h+2)) (3*h+9) := by
  obtain ⟨eq, cost⟩ := Trace.doubleLoop_spec (h+2)
  exact ⟨eq, by rw [eq, Nat.size_pow], cost.mono (by omega)⟩

/-- Polynomial for the supplied walk meter at maximum precision. Here `u`
bounds a log operand, `p` its series length and `b` the argument width. -/
def walkPrice (n : ℕ) : ℕ :=
  let s := scorePrice n
  let u := s+2
  let t := n+1+2
  let p := t+1+1+u
  let b := 20*(u+1)+20
  let seriesCost := (p+2)*(p+2)*(2*b+47)+2*b+40
  let natCost := 2*seriesCost+10*u+40+(t+1)
  let ratCost := 2*natCost+u+t+12
  let trialCost := ratCost+10*s+60
  (n+2+1)*(trialCost+s+(n+1)+15)

theorem walkPrice_eq (n : ℕ) :
    walkPrice n = walkCap (n+1) (scorePrice n) (n+2) := by
  simp only [walkPrice, walkCap, trialCap, ratLogCap, natLogCap, logPrice, pow_two]

/-- Width and cost at every reachable prefix of the exact integer walk. -/
theorem prefix_bound {h n k : ℕ} {s : Frac} (hs : s.width ≤ scorePrice n)
    (hn : h ≤ n) (hk : k ≤ h+2) :
    Fits (gridWalk s (h+1) (2^(h+2)) (Nat.two_pow_pos _) k) (walkPrice n) := by
  have room := score_room n
  apply (gridWalk_bound (h+1) s (scorePrice n) hs (by omega) k hk).mono
  rw [walkPrice_eq]
  unfold walkCap trialCap ratLogCap
  gcongr
  · omega
  · apply natLogCap_mono <;> omega

/-- Load h and form the level, depth and comparison precision. Reserve
three words across doubling and four across the walk (including D). The
seven setup operations include copies of depth for both loops and of D. -/
def bisectRun (h : ℕ) (s : Frac) : Eval (ℤ × ℤ) :=
  let a := h+1
  let k := a+1
  let p := Trace.doubleLoop k
  let u := Trace.walk s a p.out (Trace.doubleLoop_pos k) k
  ⟨u.out, max 2 (max (Trace.bits (a+2)) (max p.bits u.bits)),
    max 4 (max (3+p.slots) (4+u.slots)), p.ops+7+u.ops⟩

theorem bisectRun_eq (h s) :
    bisectRun h s =
      let p := twoPower (h+2)
      let u := gridWalk s (h+1) (2^(h+2)) (Nat.two_pow_pos _) (h+2)
      ⟨u.out, max 2 (max (h+1+2).size (max p.bits u.bits)),
        max 4 (max (3+p.slots) (4+u.slots)), p.ops+7+u.ops⟩ := by
  simp only [bisectRun, Trace.walk_eq, Trace.bits_eq, Trace.doubleLoop_eq, (twoPower_spec _).1]

theorem bisectRun_bound {n h : ℕ} {s : Frac} (hs : s.width ≤ scorePrice n) (hn : h ≤ n) :
    Fits (bisectRun h s) (walkPrice n+3*n+16) := by
  obtain ⟨_,_,_⟩ := prefix_bound hs hn (le_refl (h+2))
  obtain ⟨_,_,_⟩ := (twoPower_spec (h+2)).2
  have := size_self (h+1+2)
  simp only [bisectRun_eq, Fits]
  omega

/-- Hold both score words over the entire bisection. -/
def fine (h : ℕ) (x : ℚ) := keep (score h x) (bisectRun h)

theorem fine_val (h x) :
    (fine h x).out =
      (bisect (gridTestA (scaleA (-x) piA) (h+1)) (0,2^(h+2)) (h+2)).endpoints := by
  change (bisectRun h (score h x).out).out = _
  rw [bisectRun_eq]
  exact gridWalk_val _ (h+1) _ (score_val h x) (h+2)

theorem fine_index (h x) :
    (fine h x).out.1 = gridIndex (scaleA (-x) piA) (h+1) :=
  congrArg Prod.fst (fine_val h x)

theorem fine_bracket (h x) :
    let test := gridTestA (scaleA (-x) piA) (h+1)
    let e := (fine h x).out
    test e.1 = true ∧ test e.2 = false ∧ e.2-e.1 = 1 ∧
      (bisect test (0,2^(h+2)) (h+2)).comparisons = h+2 := by
  let test := gridTestA (scaleA (-x) piA) (h+1)
  let I : ℤ × ℤ := (0,2^(h+2))
  have bracket := bisect_bracket test I (h+2) (by simp [test,I,gridTestA])
    (by simp [test,I,gridTestA,not_le.mpr (show 0 < (2 : ℤ)^(h+2) by positivity)])
  have gap := bisect_length test I (e := h+2) (n := h+2) (by simp [I]) le_rfl
  rw [fine_val]
  exact ⟨bracket.1, bracket.2, by simpa only [Nat.sub_self, pow_zero] using gap,
    bisect_comparisons ..⟩

theorem fine_range (h x) :
    0 ≤ (fine h x).out.1 ∧ (fine h x).out.1 ≤ (2 : ℤ)^(h+2) := by
  rw [fine_index]
  exact gridIndex_range _ _

/-- The walk leaves two adjacent nonnegative words on the original grid. -/
theorem fine_words (h x) :
    let e := (fine h x).out
    0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ (2 : ℤ)^(h+2) ∧
      e.1.natAbs.size ≤ h+3 ∧ e.2.natAbs.size ≤ h+3 := by
  have hi : (fine h x).out.2 ≤ (2 : ℤ)^(h+2) := by
    rw [fine_val]
    exact (bisect_mid_mem _ (0, (2 : ℤ)^(h+2)) (h+2) (by dsimp; positivity)).2.2.2
  have lo := (fine_range h x).1
  have gap := (fine_bracket h x).2.2.1
  have small (i : ℤ) (l : 0 ≤ i) (u : i ≤ 2^(h+2)) : i.natAbs.size ≤ h+3 := by
    have le : i.natAbs ≤ 2^(h+2) := by exact_mod_cast (Int.natAbs_of_nonneg l).trans_le u
    exact (Nat.size_le_size le).trans (by rw [Nat.size_pow])
  exact ⟨lo, by omega, hi, small _ lo (by omega), small _ (by omega) hi⟩

theorem fine_bound {x w} (hw : HasWidth x w) (h : ℕ) :
    Fits (fine h x) (scorePrice (w+h)+walkPrice (w+h)+3*(w+h)+18) := by
  have s := score_bound hw h
  have u := bisectRun_bound s.2 (by omega : h ≤ w+h)
  exact (keep_fits (f := bisectRun h) s u).mono (by omega)

/-- Check against the alternative reduced-rational interface. This is a
specification of the fine grid point and is not called by the integer path. -/
theorem fine_gridFromLog (h x) :
    (gridFromLog (h+1) (score h x)).out = gridWord (h+2) (fine h x).out.1 := by
  rw [gridFromLog_val _ _ _ (score_val h x), fine_index]
  rfl

theorem fine_gridFromLog_bound {x w} (hw : HasWidth x w) (h : ℕ) :
    Fits (gridFromLog (h+1) (score h x)) (gridCap (h+1) (scorePrice (w+h))) :=
  gridFromLog_bound _ (score_bound hw h)

end CVPRelease.Coin
