import ExactCVP.ReleaseCompete
import ExactCVP.ReleaseOrient

/-!
# A finite CVP algorithm for a prepared basis

The program computes its grid, draws a single shared movement list and
tries all direct positions and all ordered scale pairs. The favorable
indices and the decision which guarantee to use occur only in the proof.
-/

namespace CVPRelease.GridSolve
open CVP CVP.Parameters CVP.FixedMoves CVP.ListCard CVP.IntegerAveraging CVP.ParityMass
open GDD.Prob RationalChart Compete ActualTags
variable {p n : ℕ} {ρ δ : ℝ} (A : Spec.Basis p n) (t : Fin p → ℚ)

def decode (g : Grid.Width) : ℚ := Exact.div (Exact.integer g.1) (Exact.integer g.2)

def widths := (Grid.squares (Grid.matrixGrid A)).map decode

def blockSize (c : CVP.Parameters.Schedule) (n : ℕ) := 32 * Nat.pow 2 (labels c n)

/-- The test uses only computed GS data. It excludes unaffordable small
cuts even when that scale cannot satisfy the geometric hypotheses. -/
def allowed (d : ℕ) (q : ℚ) : Bool :=
  decide (16*d ≤ (Projector.step A q n).cut.val)

def positions (d : ℕ) := (widths A).filter (allowed A d)

theorem saved {d : ℕ} {q : ℚ} (hq : q ∈ positions A d) :
    n-(Projector.step A q n).cut.val + 16*d ≤ n := by
  have h : 16*d ≤ (Projector.step A q n).cut.val :=
    of_decide_eq_true (List.mem_filter.mp hq).2
  have := (Projector.step A q n).cut.isLt
  omega

theorem useful {d : ℕ} {q : ℚ} (hn : 0 < n) (ready : Projector.Ready A n)
    (hq : 0 < q) (mem : q ∈ widths A)
    (adm : Grid.Admissible (groupOf A) d (Real.sqrt (q:ℝ))) : q ∈ positions A d :=
  List.mem_filter.mpr ⟨mem,decide_eq_true
    (((ready.step 0 hn hq).projection.initial d adm.2.1).2.1)⟩

section Program

variable {M : Type → Type} [Monad M] (bits : RecPlan.SupplyBits M)
    (c : CVP.Parameters.Schedule) (us : List (Vec n))

def direct (u : ℚ) : M (Vec n) :=
  CleanList.choose A t <$> ListProgram.given A t u Exact.zero bits (cold c n) (n-labels c n) 4 us

def heated (search : Warm.Search n M) (u v : ℚ) : M (Vec n) :=
  boost A t (Warm.trial A t u v us bits c search) (blockSize c n)

/-- Try all pairs. The second loop need not know the good scale. -/
def walk (search : Warm.Search n M) :=
  let qs := positions A (cold c n)
  merge A t (scan A t (direct A t bits c us) qs)
    (scan A t (fun u => scan A t (heated A t bits c us search u) (positions A (hot c n))) qs)

def program (service : Spec.Basis p n → M (Vec n)) (draw : DenseCoeff.Interpreter n M) :=
  ForestInput.moving A bits service c 4 >>= fun xs =>
    walk A t bits c xs (fun w l r => Orient.program c A t w l r bits draw)

end Program

theorem decode_eq (g : Grid.Width) : decode g = (g.1:ℚ)/g.2 := by
  rw [decode, Exact.div_eq, Exact.integer_eq, Exact.integer_eq]
  simp

theorem present {q : ℚ} {g : Grid.Width} (h : g ∈ Grid.squares (Grid.matrixGrid A))
    (eq : q = (g.1:ℚ)/g.2) : q ∈ widths A :=
  List.mem_map.mpr ⟨g,h,(decode_eq g).trans eq.symm⟩

noncomputable section
variable {c : CVP.Parameters.Schedule} {S Z : FasterSVP.RAM.Program} {T : ℕ → ℕ}
    {u v : ℚ} {m : groupOf A} {us : List (Vec n)}

def search (c : CVP.Parameters.Schedule) (Z : FasterSVP.RAM.Program) (T : ℕ → ℕ) :
    Warm.Search n PMF := fun w xs ys => Orient.law c A t w xs ys Z T

theorem solves (fit : Fits c ρ δ) (ok : Regime.Valid c n) (ready : Projector.Ready A n)
    (calls : Signed.Calls Z T) (hu : 0 < u)
    (adm : Grid.Admissible (groupOf A) (cold c n) (Real.sqrt (u:ℝ)))
    (hm : ‖origin t + (m : Ambient p)‖ ^ 2 = offset (groupOf A) (origin t)) :
    Warm.Solves A t u v m c (search A t c Z T) := by
  intro w good xs hx ys hy
  exact le_trans (by norm_num : (1:ℝ)/4 ≤ 7/24)
    (Orient.success fit (ok.large fit) ready.independent hu adm hm good hx.1 hy.1 calls)

theorem cold_hit (fit : Fits c ρ δ) (ok : Regime.Valid c n) (ready : Projector.Ready A n)
    (hu : 0 < u) (gu : u ∈ widths A)
    (adm : Grid.Admissible (groupOf A) (cold c n) (Real.sqrt (u:ℝ)))
    (mass : ratio (groupOf A) (origin t) (Real.sqrt (u:ℝ)) ≤ (2:ℝ)^(n-labels c n))
    (net : Given.net A u us (cold c n) 4) (f : Warm.Search n PMF) :
    15/16 ≤ quality A t (walk A t RecPlan.fair c us f) := by
  have listed := useful A ((by decide : 0 < 4).trans_le ok.rank) ready hu gu adm
  refine le_trans ?_ (comparison A t _ _).1
  refine le_trans ?_ (included A t (direct A t RecPlan.fair c us) listed)
  rw [quality,direct,PMF.monad_map_eq_map]
  exact le_trans (by norm_num) (Given.conditional_cold A t u us fit ok ready hu adm mass net)

theorem hot_hit (fit : Fits c ρ δ) (ok : Regime.Valid c n) (ready : Projector.Ready A n)
    (hu : 0 < u) (order : u ≤ v) (gu : u ∈ widths A) (gv : v ∈ widths A)
    (lo : Grid.Admissible (groupOf A) (cold c n) (Real.sqrt (u:ℝ)))
    (adm : Grid.Admissible (groupOf A) (hot c n) (Real.sqrt (v:ℝ)))
    (net : Given.net A v us (hot c n) 4)
    {f : Warm.Search n PMF} (solve : Warm.Solves A t u v m c f)
    (freq : 1/(4*(2:ℝ)^labels c n) ≤ eventProb (Draw.fairBits n)
      {w | Usable A t m (tolerance c n u) (Real.sqrt (v:ℝ)) w}) :
    15/16 ≤ quality A t (walk A t RecPlan.fair c us f) := by
  have hn := (by decide : 0 < 4).trans_le ok.rank
  have l := useful A hn ready hu gu lo
  have r := useful A hn ready (hu.trans_le order) gv adm
  refine le_trans ?_ (comparison A t _ _).2
  refine le_trans ?_ (included A t (fun x => scan A t (heated A t RecPlan.fair c us f x)
    (positions A (hot c n))) l)
  refine le_trans ?_ (included A t (heated A t RecPlan.fair c us f u) r)
  exact amplified A t _ (B := blockSize c n)
    (Warm.hit A t u v us m f fit ok ready hu order adm net solve freq)

end
end CVPRelease.GridSolve
