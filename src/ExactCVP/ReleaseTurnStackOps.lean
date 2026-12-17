import ExactCVP.ReleaseTurnStackCore

/-! # The link word and the two cursor updates -/

namespace CVPRelease.TurnStack

open LinftySVP.Algorithm (Program State Memory run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg Checked)

open LinftySVP.Algorithm.Structured.Named.Op (lower)
open scoped RSA.Machine.Primitives
open Chunks (blockLog indirect)

def ptr : Reg := r[212]

/-- Open a frame by saving the signed parent before overwriting its slot.
At the end 212 points past the link and is ready for Spill. -/
def link : Ops :=
  [.const r[20] 257, .load r[21] r[20], .store r[212] r[21],
   .store r[20] r[212], .const r[20] 1, .add r[212] r[212] r[20]]

/-- Do not inspect the incoming 212. Recover F and the parent by successive loads. -/
def unlink : Ops :=
  [.const r[20] 257, .load r[212] r[20], .load r[21] r[212],
   .store r[20] r[21], .const r[20] 1, .add r[212] r[212] r[20]]

def advance (n : ℕ) : Ops :=
  [.const r[20] n, .add r[212] r[212] r[20]]

def publish : Ops :=
  [.const r[20] 0, .add r[212] r[225] r[20]]

def init : Ops :=
  [.const r[20] 257, .const r[21] 0, .store r[20] r[21]]

def control : Finset ℕ := {20, 21, 212, 257}

variable {W : Window} {m : Memory} {F n : ℕ}

theorem link_checked (hi : 265 ≤ F) (room : F < W.hi) (base : m 212 = (F : ℤ))
    (wide : bits (m 257) ≤ W.width) :
    ∃ u, Checked W link m u (insert F control) ∧
      u F = m 257 ∧ u 257 = (F : ℤ) ∧ u 212 = ((F+1 : ℕ) : ℤ) := by
  have diff : F ≠ 20 ∧ F ≠ 21 ∧ F ≠ 212 ∧ F ≠ 257 := by omega
  have wp : addressBits F ≤ (W.env 0).width := address_word room.le
  have wc : bits 257 ≤ (W.env 0).width := address_word (i := 257) (by omega)
  have one : bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have tiny : 1 ≤ (W.env 0).width := one
  have data := data_word (w := W) wide
  have safe : safeBlock W link m := by
    simp [link, safeBlock, safeOp, lower, Op.instruction, Op.eval, Finsupp.update_apply,
      memoryAddresses, operands, base, wp, wc, data, Ne.symm diff.2.2.1, Ne.symm diff.1]
    omega
  refine ⟨_, ⟨safe, ?_, rfl⟩, ?_, ?_, ?_⟩
  · simp [link, writesIn, lower, Op.writeAddress, Op.eval, Finsupp.update_apply, base, control, Ne.symm diff.1]
  all_goals simp [link, evalBlock, lower, Op.eval, Finsupp.update_apply, base,
    diff.1, diff.2.2.1, diff.2.2.2, Ne.symm diff.2.2.1, Ne.symm diff.1]

theorem unlink_checked (hi : 265 ≤ F) (room : F < W.hi) (base : m 257 = (F : ℤ))
    (wide : bits (m F) ≤ W.width) :
    ∃ u, Checked W unlink m u control ∧ u 257 = m F ∧ u 212 = ((F+1 : ℕ) : ℤ) := by
  have a : F ≠ 20 := by omega
  have b : F ≠ 212 := by omega
  have wp : addressBits F ≤ (W.env 0).width := address_word room.le
  have wc : bits 257 ≤ (W.env 0).width := address_word (i := 257) (by omega)
  have one : bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have tiny : 1 ≤ (W.env 0).width := one
  have data := data_word (w := W) wide
  have safe : safeBlock W unlink m := by
    simp [unlink, safeBlock, safeOp, lower, Op.instruction, Op.eval, Finsupp.update_apply,
      memoryAddresses, operands, base, wp, wc, data, a, b]
    omega
  refine ⟨_, ⟨safe, ?_, rfl⟩, ?_, ?_⟩
  · simp [unlink, writesIn, lower, Op.writeAddress, Op.eval, Finsupp.update_apply, control]
  all_goals simp [unlink, evalBlock, lower, Op.eval, Finsupp.update_apply, base, a, b]

theorem advance_checked (hi : 265 ≤ F) (room : F+1+n ≤ W.hi)
    (base : m 212 = ((F+1 : ℕ) : ℤ)) :
    ∃ u, Checked W (advance n) m u {20, 212} ∧ u 212 = ((F+1+n : ℕ) : ℤ) := by
  have wp : bits (m 212) ≤ (W.env 0).width := by rw [base]; exact address_word (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word (by omega)
  refine ⟨_, ⟨?_, ?_, rfl⟩, ?_⟩
  · simp [advance, safeBlock, safeOp, lower, Op.instruction, Op.eval, Finsupp.update_apply,
      memoryAddresses, operands, wp, wn]
    omega
  · simp [advance, writesIn, lower, Op.writeAddress]
  · simp [advance, evalBlock, lower, Op.eval, Finsupp.update_apply, base]

theorem publish_checked (room : 257 < W.hi) (wide : bits (m 225) ≤ W.width) :
    ∃ u, Checked W publish m u {20, 212} ∧ u 212 = m 225 := by
  have data := data_word (w := W) wide
  refine ⟨_, ⟨?_, ?_, rfl⟩, ?_⟩
  · simp [publish, safeBlock, safeOp, lower, Op.instruction, Op.eval, Finsupp.update_apply,
      memoryAddresses, operands, data]
    omega
  · simp [publish, writesIn, lower, Op.writeAddress]
  · simp [publish, evalBlock, lower, Op.eval, Finsupp.update_apply]

theorem init_checked (m : Memory) :
    ∃ u, Checked (win 258 0) init m u {20, 21, 257} ∧ u 257 = 0 := by
  refine ⟨_, ⟨?_, ?_, rfl⟩, ?_⟩
  · simp [init, safeBlock, safeOp, lower, Op.instruction, Op.eval, Finsupp.update_apply,
      memoryAddresses, operands, win]
    decide
  · simp [init, writesIn, lower, Op.writeAddress, Op.eval, Finsupp.update_apply]
  · simp [init, evalBlock, lower, Op.eval, Finsupp.update_apply]

theorem init_placed {P : Program} {s : State} (live : s.halted = false)
    (here : Guest.Placed P s.pc (image init)) :
    ∃ t, Paid P init 258 0 {20, 21, 257} s t ∧ t.mem 257 = 0 := by
  obtain ⟨_, h, zero⟩ := init_checked s.mem
  obtain ⟨t, q, eq⟩ := placed h live here
  exact ⟨t, q, eq.symm ▸ zero⟩

theorem link_log (hi : 265 ≤ F) (base : m 212 = (F : ℤ)) :
    blockLog link m = [none, some (.read 257 (m 257)), some (.write F (m 257)),
      some (.write 257 F), none, none] := by
  have ne : 212 ≠ F := by omega
  simp [link, blockLog, indirect, lower, Op.instruction, Op.eval, Finsupp.update_apply,
    base, ne, show 20 ≠ F by omega]

theorem unlink_log (hi : 265 ≤ F) (base : m 257 = (F : ℤ)) :
    blockLog unlink m = [none, some (.read 257 F), some (.read F (m F)),
      some (.write 257 (m F)), none, none] := by
  simp [unlink, blockLog, indirect, lower, Op.instruction, Op.eval, Finsupp.update_apply,
    base, show F ≠ 20 by omega, show F ≠ 212 by omega]

#print axioms link
#print axioms unlink
#print axioms advance
#print axioms publish
#print axioms init
#print axioms init_placed
#print axioms link_checked
#print axioms unlink_checked
#print axioms unlink_log

end CVPRelease.TurnStack
