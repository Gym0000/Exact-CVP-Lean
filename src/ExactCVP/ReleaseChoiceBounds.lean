import ExactCVP.ReleaseAllLists
import ExactCVP.ReleaseOrientWidth
import ExactCVP.ReleaseDriver
import ExactCVP.ReleaseMixedRadix

/-! # Supported widths of every stochastic selection in the grid walk -/
namespace CVPRelease.ChoiceBounds

open Spec (Basis Coeff)
open CVP.Parameters CVP.IntegerAveraging
open CVPRelease.Compete
open Twice (Fits)

variable {m n W L u : ℕ} {α : Type} {A : Basis m n} {t : Fin m → ℚ}
    {c : CVP.Parameters.Schedule} {us xs : List (Vec n)} {z : Vec n}
    {S Z : FasterSVP.RAM.Program} {U : Cost} {T : ℕ → ℕ}

def Within (u : ℕ) (μ : PMF (Vec n)) : Prop := ∀ z ∈ μ.support, Fits u z

theorem merged {μ ν : PMF (Vec n)} (a : Within u μ) (b : Within u ν) :
    Within u (merge A t μ ν) := by
  intro z hz
  rw [merge] at hz
  obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  exact OrientWidth.clean_choose_bits A t (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨a x hx,b y hy⟩)

theorem scanned {μ : α → PMF (Vec n)} {vs : List α} (ok : ∀ i ∈ vs, Within u (μ i)) :
    Within u (scan A t μ vs) := by
  induction vs with
  | nil =>
    intro z hz
    rw [scan] at hz
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    exact fun _ => Nat.zero_le _
  | cons x xs ih =>
    rw [scan]
    exact merged (ok x List.mem_cons_self) (ih fun y hy => ok y (List.mem_cons_of_mem _ hy))

theorem all_draws {μ : PMF (Vec n)} (a : Within u μ) {k : ℕ}
    (h : xs ∈ (draws μ k).support) : ∀ x ∈ xs, Fits u x := by
  induction k generalizing xs with
  | zero =>
    rw [draws] at h
    obtain rfl := (PMF.mem_support_pure_iff ..).mp h
    simp
  | succ k ih =>
    rw [draws] at h
    obtain ⟨x,hx,h⟩ := (PMF.mem_support_bind_iff ..).mp h
    obtain ⟨ys,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
    exact List.forall_mem_cons.mpr ⟨a x hx,ih hy⟩

theorem boosted {μ : PMF (Vec n)} {k : ℕ} (a : Within u μ) : Within u (boost A t μ k) := by
  intro z hz
  rw [boost] at hz
  obtain ⟨xs,hxs,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  exact OrientWidth.clean_choose_bits A t (all_draws a hxs)

structure Bounds (A : Basis m n) (t : Fin m → ℚ) (W L : ℕ) : Prop where
  independent : LinearIndependent ℚ A.col
  matrix : ∀ i j, Spine.Fits W (A i j)
  target : ∀ i, Spine.Fits W (t i)
  both : ∀ w, (∀ i, Spine.Fits W ((ActualTags.queries A t w).1 i)) ∧
              (∀ i, Spine.Fits W ((ActualTags.queries A t w).2 i))
  grid : ∀ q ∈ GridSolve.widths A, Spine.Fits W q
  wire : (Spec.svpBits A).length ≤ L

def width (m n W L : ℕ) := AllLists.outBits m n W L + 1

variable (ok : Regime.Valid c n) (bound : Bounds A t W L)
    (path : us ∈ (ForestInput.moving A RecPlan.fair (NetCall.service S U) c 4).support)
include ok bound path

theorem warm {q : ℚ} (mem : q ∈ GridSolve.positions A (hot c n))
    (v : ℚ) (Z : FasterSVP.RAM.Program) (T : ℕ → ℕ) :
    Within (width m n W L + 2)
      (Warm.trial A t v q us RecPlan.fair c (GridSolve.search A t c Z T)) := by
  intro z hz
  rw [Warm.trial] at hz
  obtain ⟨w,_,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
  rw [Warm.atTag] at hz
  obtain ⟨xs,hx,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
  obtain ⟨ys,hy,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
  have gv := bound.grid q (List.mem_filter.mp mem).1
  have left := (AllLists.lists ok bound.independent bound.matrix (bound.both w).1
    mem gv bound.wire path hx).2.2.2.1
  have right := (AllLists.lists ok bound.independent bound.matrix (bound.both w).2
    mem gv bound.wire path hy).2.2.2.1
  exact OrientWidth.law_bits (Nat.succ_pos _) (fun x m i => Nat.le_succ_of_le ((left x m).size i))
    (fun x m i => Nat.le_succ_of_le ((right x m).size i)) hz

theorem walk (Z : FasterSVP.RAM.Program) (T : ℕ → ℕ) :
    Within (width m n W L + 2)
      (GridSolve.walk A t RecPlan.fair c us (GridSolve.search A t c Z T)) := by
  apply merged
  · apply scanned
    intro q mem z hz
    have size := AllLists.direct ok bound.independent bound.matrix bound.target mem
      (bound.grid q (List.mem_filter.mp mem).1) bound.wire path hz
    exact fun i => (size.size i).trans (show AllLists.outBits m n W L ≤ width m n W L + 2
      by unfold width; omega)
  · apply scanned
    intro v _
    apply scanned
    intro q mem
    exact boosted (warm ok bound path mem v Z T)

omit path in
theorem prepared (Z : FasterSVP.RAM.Program) (S : FasterSVP.RAM.Program)
    (U : Cost) (T : ℕ → ℕ) :
    Within (width m n W L + 2) (Prepared.law A t c S Z U T) := by
  intro z hz
  rw [Prepared.law,GridSolve.program] at hz
  obtain ⟨ys,hy,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
  exact walk ok bound hy Z T z hz

end CVPRelease.ChoiceBounds
