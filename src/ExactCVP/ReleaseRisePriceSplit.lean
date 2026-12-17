import ExactCVP.ReleaseRisePriceBoundary
import ExactCVP.ReleaseRisePricePolynomial

/-! # Regressions for residual rank, empty rows and large addresses -/

namespace CVPRelease.RisePrice.Boundary

open RiseLoop
open SpineLaw (terminal confidence)
open SpineBudget (backwards_eq)
open SpineRAM (small seed)

/-- There is a non-reduced input at exact equality for a positive split.
Its one active request has a singleton child at stride zero. -/
theorem threshold (t : Fin 17 → ℚ) :
    ∃ x : Input 17 17, CacheFor x ∧ ¬ Projector.Reduced x.A ∧ x.variance = 1 ∧
      GridSolve.allowed x.A 1 x.variance = true ∧ GridSolve.allowed x.A 2 x.variance = false ∧
      x.frames.length = 2 ∧
      ∃ hj : 1 < x.frames.length, x.dist 1 = PMF.pure terminal ∧
        Supported x 1 1 hj terminal ∧ x.frames[1].cols = 1 ∧ x.frames[1].remaining = 0 ∧
        ∀ xs ∈ (x.dist 0).support, xs.length ≤ SpineBudget.rowLimit 17 1 := by
  obtain ⟨A,ind,bad,yes,no,_,_,len,each⟩ := SpineBudget.Boundary.positive_split t
  let x : Input 17 17 := ⟨A,t,1,⟨-2,-2⟩,LevelReuse.prepare A t,257,1,4096,1024⟩
  rw [backwards_eq,SpineLaw.edges_length,List.length_reverse] at len
  rw [backwards_eq] at each
  have two : x.frames.length = 2 := by change x.frames.length - 1 = 1 at len; omega
  have hi : 1 < x.frames.length := by omega
  have pair := each _ (edge (j:=0) hi)
  have last : x.dist 1 = PMF.pure terminal := x.dist_last two.symm
  have pos : 0 < x.variance := one_pos
  refine ⟨x,cacheFor_of_prepare ind rfl,bad,rfl,yes,no,two,hi,last,
    supported pos yes hi (by rw [last,PMF.mem_support_pure_iff]),pair.1,pair.2,?_⟩
  exact fun _ h => (supported pos yes x.length.1 h).rows

theorem empty_at_one {m n d : ℕ} {x : Input m n} (pos : 0 < x.variance)
    (ok : GridSolve.allowed x.A d x.variance = true) (len : x.frames.length = 3) :
    [] ∈ (x.dist 1).support := by
  have hi : 1 < x.frames.length := by omega
  have mem := (SpineBudget.Boundary.empty_tables x.A x.t pos ok).1
  rw [backwards_eq,SpineLaw.edges_length,List.length_reverse] at mem
  unfold Input.frames at len
  rw [len] at mem
  exact (dist_support_iff hi).mpr ⟨_,mem,rfl⟩

/-- At the zero cut two visits have equal start offsets. The actual
nonterminal child at the second invocation can have no rows at all. -/
theorem empty_child :
    let x := fixtureInput small seed
    ∃ h : 0+1 < x.frames.length,
      Supported x 0 1 h [] ∧ x.frames[1].cols = 2 ∧ x.frames[1].remaining = 1 ∧
      ∀ addr, SpineBudget.Emission 2 0 (x.frames[0]'x.length.1) x.frames[1]
        (ForestArgs.emitArgs 2 x.frames[1].cols x.frames[1].result.index addr) := by
  intro x
  have hi : 0+1 < x.frames.length := by rw [show x.frames = _ from three_frames]; decide
  have pos : 0 < x.variance := by decide
  have yes : GridSolve.allowed x.A 0 x.variance = true := SpineBudget.Boundary.fixture_filter.1
  have rank {fs : List (Spine.Frame 2)}
      (eq : fs = [SpineRAM.front,SpineRAM.pivot,SpineRAM.bottom]) (h : 1 < fs.length) :
      fs[1].cols = 2 ∧ fs[1].remaining = 1 := by
    subst fs
    exact (by decide : SpineRAM.pivot.cols = 2 ∧ SpineRAM.pivot.remaining = 1)
  have r := rank three_frames hi
  have empty := empty_at_one pos yes (by rw [show x.frames = _ from three_frames]; rfl)
  exact ⟨hi,supported pos yes hi empty,r.1,r.2,emission pos yes hi⟩

/-- No polynomial in the numerical pointer is used even when the initial
cursor is a power of two and each emission reserves an entire row cap. -/
theorem large_cursor (n d k r : ℕ) :
    let b := n+k+1
    let g := (SpineBudget.rowLimit n d + 1)*factor 7 r b
    (2^k + n*g).size ≤ cursorWidth 7 r b := by
  intro b g
  have hn : n ≤ b := by unfold b; omega
  have hf : (2^k).size ≤ b := by rw [Nat.size_pow]; unfold b; omega
  exact (address_size (g:=g) hf hn le_rfl).trans (growth_bits (d:=d) hn le_rfl)

#print axioms threshold
#print axioms empty_child
#print axioms large_cursor
end CVPRelease.RisePrice.Boundary
