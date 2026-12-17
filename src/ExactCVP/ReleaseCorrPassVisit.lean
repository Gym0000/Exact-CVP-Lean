import ExactCVP.ReleaseCorrPassRounds

/-! # A single price for the transfers, scoring loop, and both row copies -/

namespace CVPRelease.CorrPass

open LinftySVP.Algorithm (Program State bits)
open LinftySVP.Algorithm.Structured (At testState)
open Spec (Coeff)
open CorrBatch (Params Invocation Visit)
open Correction (count Leg)

variable {m n g b A a q k i j : ℕ} {d : Params m n} {x : Coeff n}
  {P : Program} {s z : State}

theorem unit_le {D W : ℕ} (addr : D ≤ A) (payload : W ≤ b + A) :
    1 + 3*D + (W+D+2+1)^2 ≤ price m n g b A := by
  have small : W+D+2 ≤ wordWidth m n g b A := by unfold wordWidth; omega
  have sq := Nat.pow_le_pow_left (Nat.add_le_add_right small 1) 2
  unfold price Correction.price
  omega

namespace Bounds

variable (h : Bounds d g b A)
include h

theorem copy_unit : d.unit ≤ price m n g b A := by
  rw [d.unit_eq]
  exact unit_le h.cells (max_le (h.countBits.trans (Nat.le_add_left ..))
    (Nat.add_le_add h.copyBits h.displacement))

theorem leg_time {load : Bool} {off : ℕ}
    (r : Leg P s load d.base (count d.us) d.cap d.cp off k z)
    (pos : s.pc+4 ≤ d.callPC+132) :
    z.time ≤ s.time + k*price m n g b A := by
  have bound : (max d.cp (s.pc+4)).size ≤ A := by
    apply le_trans (Nat.size_le_size _) h.addr
    unfold Correction.extent
    omega
  have pay : (Correction.window d.cp d.cap).unit (s.pc+4) ≤ price m n g b A :=
    unit_le bound (h.capBits.trans (Nat.le_add_left ..))
  rw [Nat.mul_comm k]
  exact r.span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_right k pay) _)

/-- Reassemble spill, refill, the 120-instruction body and restoration.
The factor k here is the actual number of charged instructions. -/
theorem call_time (spill : d.base+count d.us+9 < d.l.coeff)
    (hx : ∀ j, bits (x j) ≤ b) (r : Invocation d P x s z k) :
    z.time ≤ s.time + k*price m n g b A := by
  obtain ⟨l, u, f, v, p, w, j, rfl, head, fill, body, tail⟩ := r.segments
  have pos : v.pc = d.callPC+8 := by rw [fill.pc, head.pc, r.entry]
  have site : At P v.pc (Correction.code v.pc) := by
    rw [fill.pc, head.pc]
    exact r.code.left.right.right
  have ready := fill.ready (head.ready r.loaded (by decide) spill) le_rfl (by omega)
  have first := h.leg_time head (by rw [r.entry]; omega)
  have second := h.leg_time fill (by rw [head.pc, r.entry]; omega)
  have third := h.body_time site fill.live pos hx ready fill.value body
  have fourth := h.leg_time tail (by rw [body.pc, pos])
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  omega

/-- The real call and both copy spans fit the same per-visit charge. -/
theorem visit_time (spill : d.base+count d.us+9 < d.l.coeff)
    (hx : ∀ j, bits (x j) ≤ b) (r : Visit d P a q i j x s z k) :
    z.time ≤ s.time + (d.callSteps + (16*n+20))*price m n g b A := by
  obtain ⟨_, u, _, v, _, _, load, call, emit⟩ := r.parts
  have start := load.time.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ h.copy_unit) _)
  have mid := (h.call_time spill hx call).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ call.steps) _)
  have last := emit.time.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ h.copy_unit) _)
  have sum : d.callSteps + (16*n+20) =
      CorrBatch.loadTicks n + d.callSteps + CorrBatch.emitTicks n := by
    unfold CorrBatch.loadTicks CorrBatch.emitTicks CorrBatch.copyTicks
    omega
  rw [sum, Nat.add_mul, Nat.add_mul, Nat.mul_comm (CorrBatch.loadTicks n),
    Nat.mul_comm (CorrBatch.emitTicks n)]
  unfold Params.callSteps
  omega

theorem jump_time {reg target : ℕ} (pos : target ≤ d.limit) (low : reg ≤ d.limit)
    (small : bits (s.mem reg) ≤ A) :
    (testState reg target s).time ≤ s.time + price m n g b A := by
  have size := (Nat.size_le_size (pos.trans (le_max_right ..))).trans h.cells
  have regSize := (Nat.size_le_size (low.trans (le_max_right ..))).trans h.cells
  change s.time + (1 + reg.size + target.size + bits (s.mem reg)) ≤ _
  unfold price Correction.price wordWidth
  omega

end Bounds

#print axioms Bounds.copy_unit
#print axioms Bounds.call_time
#print axioms Bounds.visit_time
#print axioms Bounds.jump_time

end CVPRelease.CorrPass
