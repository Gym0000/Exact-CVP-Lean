import ExactCVP.ReleaseIssued
import ExactCVP.ReleaseClipRAM

/-!
# Storage for an issued query followed by clipping

The two new buffers have exclusive ends at or below the wire header.
The left and right input tables may still overlap. The six additional
registers are required only at entry to the issued code.
-/

namespace CVPRelease.IssuedClip

open LinftySVP.Algorithm (Memory Program State bits)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open ShortBits (cap)
open Issued (dst frontier)
open Spec (Basis svpBits)
open MatVec (Mat)
open CVPRelease.Flow (Exit)
open Simulation (Mark)

variable {m n b q r p z o u l w f T : ℕ} {a e : ℤ} {X : Mat m n} {D : Mat n n}
  {Q : Basis m n} {H S : Program} {s : State} {μ : PMF (Exit Mark)} {y : Exit Mark}

/-- The zero target at z and the output at o are write-only on entry.
Both also avoid the normalized fraction table at r. -/
structure Layout (b q r p z o m n : ℕ) : Prop extends Issued.Layout b q r p m n where
  originalHigh : 258 ≤ b
  zeroHigh : 258 ≤ z
  outputHigh : 258 ≤ o
  zeroEnd : z + m ≤ p
  outputEnd : o + n ≤ p
  leftZero : Disjoint (rg b (m*n)) (rg z m)
  leftOutput : Disjoint (rg b (m*n)) (rg o n)
  rightZero : Disjoint (rg q (n*n)) (rg z m)
  rightOutput : Disjoint (rg q (n*n)) (rg o n)
  fieldZero : Disjoint (rg r (QueryRAM.count m n)) (rg z m)
  fieldOutput : Disjoint (rg r (QueryRAM.count m n)) (rg o n)
  separate : Disjoint (rg z m) (rg o n)

/-- The only extra entry data. No scratch word or previous result is read. -/
structure Reserved (m b z u o : ℕ) (e : ℤ) (t : Memory) : Prop where
  rows : t 240 = (m : ℤ)
  matrix : t 241 = (b : ℤ)
  target : t 242 = (z : ℤ)
  scale : t 243 = e
  exponent : t 244 = (u : ℤ)
  output : t 245 = (o : ℤ)

/-- Here w is the issued input width (which includes the scale), f is
the magnitude width of the multiplier and l is the actual wire length. -/
def width (w f l : ℕ) := max f (max w (cap l))

def window (p l w m n u : ℕ) :=
  ClipRAM.window (frontier p l) (MatVec.outWidth w n) m n u

theorem width_input : w ≤ width w f l :=
  (le_max_left ..).trans (le_max_right ..)

theorem width_factor : f ≤ width w f l := le_max_left ..

theorem width_exponent : bits (u : ℤ) ≤ (window p l w m n u).width := by
  have hu : u.size ≤ u := Nat.size_le.mpr Nat.lt_two_pow_self
  change u.size ≤ ClipRAM.width _ _ _ _
  unfold ClipRAM.width
  omega

theorem before_table (p l : ℕ) : p ≤ dst p l := by
  unfold dst Issued.out
  omega

theorem rank_cap (fit : n ≤ l) : n ≤ cap l := by
  cases l with
  | zero => exact fit
  | succ l => exact fit.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos l))

theorem run_cap (h : Issued.Run H S s b q r p e a X D Q T μ) :
    n ≤ cap (svpBits Q).length := by
  obtain ⟨_,_,_,_,built,_⟩ := h.linked
  exact built.ready.fit

theorem Layout.finish (lay : Layout b q r p z o m n) (fit : n ≤ cap l) :
    ClipRAM.FinishLayout (window p l w m n u) q (dst p l) b z o m n := by
  have lo := before_table p l
  have hi : p ≤ (window p l w m n u).hi :=
    lo.trans (Nat.le_add_right (dst p l) (cap l))
  have hv := lay.toLayout.high
  refine ⟨⟨lay.rightHigh, by omega, by have := lay.outputHigh; omega, lay.rightEnd.trans hi,
    Nat.add_le_add_left fit _, lay.outputEnd.trans hi, lay.rightOutput,
    apart_disjoint (.inr (lay.outputEnd.trans lo))⟩,
    ⟨⟨lay.originalHigh, lay.zeroHigh, lay.outputHigh, lay.leftEnd.trans hi, lay.zeroEnd.trans hi,
      lay.outputEnd.trans hi⟩, lay.leftZero, lay.leftOutput, lay.separate⟩, lay.rightZero,
    apart_disjoint (.inr (lay.zeroEnd.trans lo))⟩

/-- Frame calculation for all sixteen caller registers, on every reply. -/
theorem saved (h : Issued.Run H S s b q r p e a X D Q T μ) (hy : y ∈ μ.support)
    (i : ℕ) (lo : 240 ≤ i) (hi : i < 256) : y.state.mem i = s.mem i := by
  have := h.layout.fieldHigh
  have := h.layout.high
  apply h.frame hy
  rw [Issued.mem_writes, QueryRAM.wire_mem, Issued.mem_changes, dst, Issued.out]
  omega

theorem Reserved.survives (entry : Reserved m b z u o e s.mem)
    (h : Issued.Run H S s b q r p e a X D Q T μ) (hy : y ∈ μ.support) :
    Reserved m b z u o e y.state.mem :=
  ⟨(saved h hy _ (by decide) (by decide)).trans entry.rows,
    (saved h hy _ (by decide) (by decide)).trans entry.matrix,
    (saved h hy _ (by decide) (by decide)).trans entry.target,
    (saved h hy _ (by decide) (by decide)).trans entry.scale,
    (saved h hy _ (by decide) (by decide)).trans entry.exponent,
    (saved h hy _ (by decide) (by decide)).trans entry.output⟩

end CVPRelease.IssuedClip
