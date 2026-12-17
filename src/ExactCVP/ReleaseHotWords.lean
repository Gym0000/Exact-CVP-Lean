import ExactCVP.ReleaseHotMeter

/-! # Every signed word of the inner call frame is affordable

The old scratch word 158 is overwritten, so it does not occur in the bound.
The newly installed right-hand pointers are measured at the physical
finish of the shared setup.
-/
namespace CVPRelease.HotPair
open LinftySVP.Algorithm (State Memory Program bits)
open Spec (Basis Coeff)
open TapeRAM (Tape)
open SpineLaw (Rows)
open HotSetup (finish shift)
open ListHeaders (Side Call)
open HotFrames (Words left)
open CVP.Parameters (Schedule)

variable {m n p f b d : ℕ} {B : Basis m n} {t : Fin m → ℚ}
    {w : Tape n} {x z : State} {c : Call} {us : Rows n}

structure Scalars (c : Call) (d : ℕ) : Prop where
  count : c.K.size ≤ d
  split : c.split.size ≤ d
  exponent : c.a.size ≤ d
  num : c.x.size ≤ d
  den : c.y.size ≤ d
  tol : bits c.b ≤ d
  div : bits c.q ≤ d

theorem frame_words (h : Begin B t p us c x) (r : HotSetup.Ready true x p c.F b B t w z)
    (ticket : Scalars c d) (link : bits (x.mem 257) ≤ d)
    (trials : (ForestInput.count n 4).size ≤ d)
    (size : (finish c.F m n).size ≤ d) (dim : m.size ≤ d) (rank : n.size ≤ d) :
    Words d z.mem := by
  have narrow {i : ℕ} (hi : i ≤ finish c.F m n) :
      bits (i:ℤ) ≤ d := (Nat.size_le_size hi).trans size
  have bound := (ListHeaders.Side.right.bounds c.F m n)
  have top := bound.2.2
  have high : c.F ≤ finish c.F m n := by
    rw [HotSetup.finish_add];exact Nat.le_add_right ..
  have fields := (h.setup r).1.fields
  have hdr := r.result.ports
  have score := (h.setup r).2
  have ptr := r.result.ptr
  refine ⟨by rw [r.kept.marker];exact link,?_⟩
  intro i hi ne
  change i ∈ [158,232,234,239,240,241,221,222,224,105,120,123,126,152,153,154,155] at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · contradiction
  · rw [ptr.right]
    apply narrow
    change Side.right.base c.F m n ≤ _
    have bnd := bound.2.1
    rw [WarmClear.after_eq] at bnd
    omega
  · rw [ptr.second]
    exact narrow ((Nat.le_add_right ..).trans top)
  · rw [hdr.base]
    exact narrow ((ListHeaders.rows_base h.rows).trans high)
  · rw [hdr.cols];exact rank
  · rw [hdr.rows];exact dim
  · rw [score.matrix];exact narrow ((Nat.le_add_right ..).trans score.xEnd)
  · rw [score.target];exact narrow ((Nat.le_add_right ..).trans score.vEnd)
  · rw [r.result.movement];exact narrow (((Nat.le_add_right ..).trans h.rows.room).trans high)
  · rw [fields.count];exact ticket.count
  · rw [fields.split];exact ticket.split
  · rw [fields.exponent];exact ticket.exponent
  · rw [r.kept.bank _ (by decide) (by decide),h.reps]
    exact trials
  · rw [fields.x];exact ticket.num
  · rw [fields.y];exact ticket.den
  · rw [fields.b];exact ticket.tol
  · rw [fields.q];exact ticket.div

#print axioms frame_words
end CVPRelease.HotPair
