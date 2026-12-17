import ExactCVP.ReleaseCorrSpaceCode

/-! # The raw entry, computed layout and protected intervals -/

namespace CVPRelease.CorrSpace

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open ScoreRAM (clearedX clearedV)
open Edge (TableAt RowAt)
open CorrBatch (Rows Buffers)

variable {m n K R w : ℕ} {p : Plan} {u v : Memory}
  {B : Basis m n} {t : Fin m → ℚ} {us roots : List (Coeff n)}

/-- The only ten live direct registers on entry. -/
structure Args (p : Plan) (m n K R : ℕ) (u : Memory) : Prop where
  rows : u 120 = ↑m
  cols : u 121 = ↑n
  matrix : u 122 = ↑p.matrix
  target : u 123 = ↑p.target
  moves : u 124 = ↑p.moves
  number : u 125 = ↑K
  budget : u 126 = ↑p.cap
  input : u 127 = ↑p.roots
  count : u 128 = ↑R
  free : u 129 = ↑p.free

/-- Each array is independently addressed. There is no ordering or
disjointness condition between input arrays. The root lower bound is
the one required by the batch interface. -/
structure Bounds (p : Plan) (m n K R : ℕ) : Prop where
  matrix : 257 ≤ p.matrix
  target : 257 ≤ p.target
  moves : 257 ≤ p.moves
  roots : 258 ≤ p.roots
  matrixEnd : p.matrix + m*n ≤ p.free
  targetEnd : p.target + m ≤ p.free
  movesEnd : p.moves + K*n ≤ p.free
  rootsEnd : p.roots + R*n ≤ p.free

/-- Original rational instance, stored move prefix and ordered root list.
No contents are prescribed at or beyond the frontier. -/
structure Entry (p : Plan) (B : Basis m n) (t : Fin m → ℚ)
    (us roots : List (Coeff n)) (u : Memory) : Prop where
  args : Args p m n us.length roots.length u
  bounds : Bounds p m n us.length roots.length
  matrix : TableAt u p.matrix (clearedX B t)
  target : RowAt u p.target (clearedV B t)
  moves : Rows u p.moves us
  rows : Rows u p.roots roots

/-- The final four ports remain available for the next caller. -/
structure Extra (p : Plan) (m n K R : ℕ) (u : Memory) : Prop where
  input : u 108 = ↑p.roots
  count : u 109 = ↑R
  output : u 110 = ↑p.free
  next : u 111 = ↑(p.stop m n K R)

structure Result (p : Plan) (B : Basis m n) (t : Fin m → ℚ)
    (us roots : List (Coeff n)) (u : Memory) : Prop where
  raw : CorrInit.Raw (p.config m n us.length roots.length) B t us u
  extra : Extra p m n us.length roots.length u
  buffers : Buffers (p.base n roots.length) p.roots p.free roots.length n
  rows : Rows u p.roots roots
  original : Entry p B t us roots u

/-- Use a separate scalar width for R, even when n is zero. -/
def Plan.window (p : Plan) (m n K R w : ℕ) : Window :=
  ⟨258, p.stop m n K R, w + p.cap.size + R.size, by decide⟩

theorem Plan.order (p : Plan) (m n K R : ℕ) :
    p.free ≤ p.base n R ∧ p.base n R ≤ p.current n K R ∧
    p.current n K R + n = p.x n K R ∧ p.x n K R + m*n = p.y m n K R ∧
    p.y m n K R + m = p.gap m n K R ∧ p.gap m n K R + n = p.table m n K R ∧
    p.table m n K R + K*n = p.stop m n K R := by
  refine ⟨Nat.le_add_right .., ?_, rfl, rfl, rfl, rfl, rfl⟩
  unfold current
  omega

theorem Bounds.high (h : Bounds p m n K R) : 258 ≤ p.free :=
  h.roots.trans ((Nat.le_add_right ..).trans h.rootsEnd)

theorem Bounds.buffers (h : Bounds p m n K R) :
    Buffers (p.base n R) p.roots p.free R n :=
  ⟨h.roots, h.high, h.rootsEnd.trans (Nat.le_add_right ..), le_rfl, .inl h.rootsEnd⟩

theorem Bounds.space (h : Bounds p m n K R) :
    CorrInit.Space (p.config m n K R) m n (K+1) := by
  have ord := p.order m n K R
  constructor
  · exact h.high.trans ord.1
  · exact le_rfl
  · exact Nat.le_add_right ..
  · rw [Plan.cp_eq, Plan.up_eq]
    omega
  · intro i j
    rw [Plan.up_eq, mem_rg]
    change ¬(p.gap m n K R ≤ p.x n K R + i.val*n + j.val ∧ _)
    have := Edge.flat_bound i j
    omega
  · intro i
    rw [Plan.up_eq, mem_rg]
    change ¬(p.gap m n K R ≤ p.y m n K R + i.val ∧ _)
    omega

theorem Bounds.limits (h : Bounds p m n K R) (w : ℕ) :
    let hi := (p.window m n K R w).hi
    256 < hi ∧ p.free ≤ hi ∧ p.roots ≤ hi ∧ m ≤ hi ∧ n ≤ hi ∧ K ≤ hi := by
  have := h.high
  have := h.rootsEnd
  have := p.order m n K R
  have k : K ≤ p.current n K R := by unfold Plan.current; omega
  change 256 < p.stop m n K R ∧ _
  simp only [Plan.window]
  omega

/-- Uninitialized cells before X include all survivor slots, the scores,
descriptor, control words, candidates, and current point. -/
structure Protected (p : Plan) (m n K R : ℕ) (u v : Memory) : Prop where
  args : ∀ i, 120 ≤ i → i < 130 → v i = u i
  prior : ∀ i, 257 ≤ i → i < p.free → v i = u i
  answer : ∀ i, p.free ≤ i → i < p.base n R → v i = u i
  workspace : ∀ i, p.base n R ≤ i → i < p.x n K R → v i = u i
  zeroRow : ∀ i, p.gap m n K R ≤ i → i < p.table m n K R → v i = u i
  tail : ∀ i, p.stop m n K R ≤ i → v i = u i

theorem Bounds.protected (h : Bounds p m n K R) (fr : SameOutside (writes p m n K R) u v) :
    Protected p m n K R u v := by
  have := h.high
  have := p.order m n K R
  constructor <;> intros <;> apply fr <;> rw [mem_writes] <;> omega

theorem Args.keep (h : Args p m n K R u)
    (fr : ∀ i, 120 ≤ i → i < 130 → v i = u i) : Args p m n K R v := by
  constructor <;> rw [fr _ (by decide) (by decide)]
  · exact h.rows
  · exact h.cols
  · exact h.matrix
  · exact h.target
  · exact h.moves
  · exact h.number
  · exact h.budget
  · exact h.input
  · exact h.count
  · exact h.free

theorem Entry.keep (h : Entry p B t us roots u)
    (pr : Protected p m n us.length roots.length u v) : Entry p B t us roots v := by
  obtain ⟨args, b, mat, tar, mov, rows⟩ := h
  have ⟨_, _, _, _, _, _, _, _⟩ := b
  refine ⟨args.keep pr.args, b, ?_, ?_, mov.keep ?_, rows.keep ?_⟩
  · intro i j
    have := Edge.flat_bound i j
    exact (pr.prior _ (by omega) (by omega)).trans (mat i j)
  · intro i
    exact (pr.prior _ (by omega) (by omega)).trans (tar i)
  · exact fun i lo hi => pr.prior i (by omega) (by omega)
  · exact fun i lo hi => pr.prior i (by omega) (by omega)

#print axioms Bounds.space
#print axioms Bounds.protected
#print axioms Entry.keep

end CVPRelease.CorrSpace
