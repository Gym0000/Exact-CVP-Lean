import ExactCVP.ReleaseTinyChooseResult

/-!
# Placement, frames and bit costs

The tight window ends at the next free address. It uses the maximum
magnitude width over the input arrays, independent of the contents of
registers about to be overwritten and of the old score cells.
-/

namespace CVPRelease.TinyChoose

open LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Spec (Basis)
open Edge (RowAt Fits FitsTable)
open ScoreRAM (scoreWidth window window_fits window_width window_price tickPrice Returned)

variable {m n k p q a out w L : ℕ} {s : LinftySVP.Algorithm.Memory} {W : Window}
  {A : Basis m n} {t : Fin m → ℚ} {e : ℤ}
  {X : IntTable m n} {y : Fin m → ℤ} {Z : IntTable k n}
  {P : LinftySVP.Algorithm.Program} {x : LinftySVP.Algorithm.State}

/-- The measured parameter can equivalently be bounded by the abstract
input widths, without a register bound or any circular output bound. -/
theorem Handoff.width_iff (h : Handoff p q a out X y Z s) :
    measured s p q a m n k ≤ w ↔ FitsTable w X ∧ Fits w y ∧ FitsTable w Z := by
  refine ⟨h.fits, ?_⟩
  rintro ⟨hx, hy, hz⟩
  rw [measured_le]
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [Edge.tableAt_iff_flat.mp h.matrix ⟨j,hj⟩]
    exact hx _ _
  · intro j hj
    rw [h.target ⟨j,hj⟩]
    exact hy _
  · intro j hj
    rw [Edge.tableAt_iff_flat.mp h.coeff ⟨j,hj⟩]
    exact hz _ _

/-- Exact payload and memory endpoint for the call. -/
def arena (s : LinftySVP.Algorithm.Memory) (p q a out m n k : ℕ) :=
  window (out+k) (measured s p q a m n k) m n

/-- Upper bound on the increment of the real machine clock. -/
def charge (H L w m n k : ℕ) := tickPrice H L w m n * budget m n k

theorem charge_eq (H L w m n k : ℕ) :
    charge H L w m n k =
      k * ((m * (10*n + 17) + 35) *
        (1 + 3*(max H L).size + (4*w + 2*n.size + m.size + (max H L).size + 6)^2)) := by
  rw [charge, budget, Nat.mul_comm (tickPrice ..), Nat.mul_assoc]
  rfl

/-- Returning form for composition inside an enclosing window. -/
theorem contract (scale : Scaled A t X y e) (order : Ordered A t Z)
    (l : Layout p q a out m n k) (top : out+k ≤ W.hi) (h : Handoff p q a out X y Z s)
    (hw : measured s p q a m n k ≤ w) (wide : scoreWidth w m n + 1 ≤ (W.env 0).width) :
    Runs W text s (ticks m n k) (writes out k) (fun b =>
      Result p q a out w A t e X y Z s b ∧ SameOutside (writes out k) s b) ∧
    PrefixIn text s (ticks m n k) (writes out k) ∧ ticks m n k ≤ budget m n k := by
  obtain ⟨_, path, r⟩ := exact_result scale order l top h hw wide
  exact ⟨path.runs ⟨r, path.frame⟩, path.writes, rate _ _ _ order.positive⟩

/-- At every supported prefix the original seven registers and the three
arrays still give the same handoff. The caller's other high arrays survive too. -/
def PrefixSafe (P : LinftySVP.Algorithm.Program) (x : LinftySVP.Algorithm.State)
    (p q a out : ℕ) (X : IntTable m n) (y : Fin m → ℤ) (Z : IntTable k n) : Prop :=
  ∀ j ≤ ticks m n k, ∀ z ∈ (LinftySVP.Algorithm.run P j x).support,
    Preserved out k x.mem z.mem ∧ Handoff p q a out X y Z z.mem

theorem placed (scale : Scaled A t X y e) (order : Ordered A t Z)
    (l : Layout p q a out m n k) (top : out+k ≤ W.hi) (h : Handoff p q a out X y Z x.mem)
    (hw : measured x.mem p q a m n k ≤ w) (wide : scoreWidth w m n + 1 ≤ (W.env 0).width)
    (live : x.halted = false) (code : At P x.pc (program x.pc)) (limit : x.pc+71 ≤ L) :
    ∃ b : LinftySVP.Algorithm.State, b.pc = x.pc+71 ∧ b.halted = false ∧
      Result p q a out w A t e X y Z x.mem b.mem ∧ Span W L P x b (ticks m n k) ∧
      b.time ≤ x.time + W.unit L * ticks m n k ∧
      WritePrefix P x (ticks m n k) (writes out k) ∧
      SameOutside (writes out k) x.mem b.mem ∧ PrefixSafe P x p q a out X y Z := by
  obtain ⟨_, path, r⟩ := exact_result scale order l top h hw wide
  obtain ⟨b, pc, alive, result, span, cost, pre, fr⟩ :=
    path.placed (post := Result p q a out w A t e X y Z x.mem) r P x rfl live code L limit
  refine ⟨b, pc, alive, result, span, cost, pre, result.keep.frame, ?_⟩
  exact fun j hj z hz => ⟨preserved l.high (fr j hj z hz), h.keep l (fr j hj z hz)⟩

/-- No external word, charge or scratch hypotheses. The endpoints used
in the address price are the one-past-data and one-past-code addresses. -/
theorem from_memory (scale : Scaled A t X y e) (order : Ordered A t Z)
    (l : Layout p q a out m n k) (h : Handoff p q a out X y Z x.mem)
    (live : x.halted = false) (code : At P x.pc (program x.pc)) :
    let w := measured x.mem p q a m n k
    let H := out+k
    let L := x.pc+71
    ∃ b, Returned H L w m n P x b 71 (ticks m n k) (budget m n k) (writes out k) ∧
      Span (window H w m n) L P x b (ticks m n k) ∧
      Result p q a out w A t e X y Z x.mem b.mem ∧
      SameOutside (writes out k) x.mem b.mem ∧ PrefixSafe P x p q a out X y Z ∧
      b.time ≤ x.time + charge H L w m n k := by
  intro w H L
  obtain ⟨b, pc, alive, r, span, cost, pre, fr, all⟩ :=
    placed (W := window H w m n) scale order l le_rfl h le_rfl (window_fits ..) live code le_rfl
  have bound := rate m n k order.positive
  have paid : b.time ≤ x.time + charge H L w m n k := by
    rw [charge, ← window_price]
    exact cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _)
  refine ⟨b, ⟨span.run, pc, alive, bound, ?_, paid, pre, ?_⟩, span, r, fr, all, paid⟩
  · rw [← window_width]
    exact span.prefix
  · exact fun j hj z hz => (all j hj z hz).1.frame

#print axioms Handoff.width_iff
#print axioms charge_eq
#print axioms contract
#print axioms placed
#print axioms from_memory

end CVPRelease.TinyChoose
