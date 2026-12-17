import ExactCVP.ReleaseTurnStackRuns

/-! # A ten-instruction adapter for a guest that may destroy word 257

The two halves communicate only through the guest's frontier at 129 and the
word immediately below it. The guest may use all low temporaries and 257.
-/

namespace CVPRelease.TurnStack

open LinftySVP.Algorithm (Program State Memory run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg Checked)

open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open Chunks (blockLog indirect)
open Spec (Coeff)
open OrientFork (Resident)

def backup : Ops :=
  [.const r[20] 257, .load r[21] r[20], .store r[129] r[21],
   .const r[20] 1, .add r[129] r[129] r[20]]

def recover : Ops :=
  [.const r[20] 1, .sub r[21] r[129] r[20], .load r[21] r[21],
   .const r[20] 257, .store r[20] r[21]]

def backupWrites (H : ℕ) : Finset ℕ := {20, 21, 129, H}
def recoverWrites : Finset ℕ := {20, 21, 257}

structure Backed (H : ℕ) (m a : Memory) : Prop where
  high : 265 ≤ H
  frame : SameOutside (backupWrites H) m a
  saved : a H = m 257
  cursor : a 129 = ((H+1 : ℕ) : ℤ)

/-- Only endpoint equalities. There is deliberately no field about 257. -/
structure SwitchExit (H : ℕ) (a b : Memory) : Prop where
  cursor : b 129 = a 129
  prior : ∀ i, 265 ≤ i → i < H+1 → b i = a i

variable {H n : ℕ} {m a b v : Memory} {W : Window} {x : Coeff n}
    {P : Program} {s t z : State}

theorem Backed.clean (h : Backed H m a) (tail : Guest.Clean H m) : Guest.Clean (H+1) a := by
  have := h.high
  intro i hi
  exact (h.frame i (by simp [backupWrites]; omega)).trans (tail i (by omega))

theorem backup_checked (hi : 265 ≤ H) (room : H < W.hi) (base : m 129 = (H : ℤ))
    (wide : bits (m 257) ≤ W.width) :
    ∃ a, Checked W backup m a (backupWrites H) ∧ Backed H m a := by
  have wp : addressBits H ≤ (W.env 0).width := address_word room.le
  have wc : bits 257 ≤ (W.env 0).width := address_word (i := 257) (by omega)
  have tiny : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have data := data_word (w := W) wide
  have safe : safeBlock W backup m := by
    simp [backup, safeBlock, safeOp, lower, Op.instruction, Op.eval, Finsupp.update_apply,
      memoryAddresses, operands, base, wp, wc, data, show 129 ≠ H by omega]
    omega
  have targets : writesIn (backupWrites H) backup m := by
    simp [backup, writesIn, lower, Op.writeAddress, Op.eval, Finsupp.update_apply, base, backupWrites]
  refine ⟨_, ⟨safe, targets, rfl⟩, hi, evalBlock_frame targets, ?_, ?_⟩ <;>
    simp [backup, evalBlock, lower, Op.eval, Finsupp.update_apply, base,
      show H ≠ 20 by omega, show H ≠ 129 by omega, show 129 ≠ H by omega]

theorem recover_checked (hi : 265 ≤ H) (room : H < W.hi) (base : b 129 = ((H+1 : ℕ) : ℤ))
    (wide : bits (b H) ≤ W.width) :
    ∃ v, Checked W recover b v recoverWrites ∧ v 257 = b H := by
  have wp : addressBits H ≤ (W.env 0).width := address_word room.le
  have wh : bits ((H : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word room
  have wc : bits 257 ≤ (W.env 0).width := address_word (i := 257) (by omega)
  have tiny : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have data := data_word (w := W) wide
  have safe : safeBlock W recover b := by
    simp [recover, safeBlock, safeOp, lower, Op.instruction, Op.eval, Finsupp.update_apply,
      memoryAddresses, operands, base, wp, wc, wh, data, show H ≠ 20 by omega, show H ≠ 21 by omega]
    omega
  refine ⟨_, ⟨safe, ?_, rfl⟩, ?_⟩
  · simp [recover, writesIn, lower, Op.writeAddress, Op.eval, Finsupp.update_apply, recoverWrites]
  · simp [recover, evalBlock, lower, Op.eval, Finsupp.update_apply, base,
      show H ≠ 20 by omega, show H ≠ 21 by omega]

theorem backup_log (base : m 129 = (H : ℤ)) :
    blockLog backup m = [none, some (.read 257 (m 257)), some (.write H (m 257)), none, none] := by
  simp [backup, blockLog, indirect, lower, Op.instruction, Op.eval, Finsupp.update_apply, base]

theorem recover_log (hi : 265 ≤ H) (base : b 129 = ((H+1 : ℕ) : ℤ)) :
    blockLog recover b = [none, none, some (.read H (b H)), none, some (.write 257 (b H))] := by
  simp [recover, blockLog, indirect, lower, Op.instruction, Op.eval, Finsupp.update_apply,
    base, show H ≠ 20 by omega, show H ≠ 21 by omega]

theorem SwitchExit.cell (g : SwitchExit H a b) (h : Backed H m a) : b H = m 257 :=
  (g.prior H h.high (Nat.lt_succ_self _)).trans h.saved

theorem SwitchExit.result (g : SwitchExit H a b) (h : Backed H m a)
    (row : Resident (H+1) x b) (fr : SameOutside recoverWrites b v) (load : v 257 = b H) :
    Returned H m x v := by
  refine ⟨⟨load.trans (g.cell h), ?_⟩, retain_row row (Nat.le_succ _)
    (fr _ (by decide)) (fr _ (by decide)) (fun _ _ => fr _ (by simp [recoverWrites]; omega))⟩
  intro i lo lt
  exact (fr _ (by simp [recoverWrites]; omega)).trans
    ((g.prior i lo (by omega)).trans (h.frame _ (by simp [backupWrites]; omega)))

theorem backup_runs (hi : 265 ≤ H) (room : H < W.hi) (base : m 129 = (H : ℤ))
    (wide : bits (m 257) ≤ W.width) :
    Runs W (block backup) m 5 (backupWrites H) (Backed H m) ∧
    PrefixIn (block backup) m 5 (backupWrites H) := by
  obtain ⟨_, c, out⟩ := backup_checked hi room base wide
  exact ⟨c.exactRun.runs out, c.exactRun.writes⟩

theorem recover_runs (h : Backed H m a) (g : SwitchExit H a b) (row : Resident (H+1) x b)
    (room : H < W.hi) (wide : bits (m 257) ≤ W.width) :
    Runs W (block recover) b 5 recoverWrites (Returned H m x) ∧
    PrefixIn (block recover) b 5 recoverWrites := by
  obtain ⟨_, c, out⟩ := recover_checked h.high room (g.cursor.trans h.cursor)
    (by rw [g.cell h]; exact wide)
  exact ⟨c.exactRun.runs (g.result h row c.frame out), c.exactRun.writes⟩

theorem backup_placed (hi : 265 ≤ H) (base : s.mem 129 = (H : ℤ))
    (live : s.halted = false) (here : Guest.Placed P s.pc (image backup)) :
    ∃ t, Paid P backup (H+1) (bits (s.mem 257)) (backupWrites H) s t ∧ Backed H s.mem t.mem := by
  obtain ⟨_, c, out⟩ := backup_checked (W := win (H+1) (bits (s.mem 257))) hi
    (Nat.lt_succ_self _) base le_rfl
  obtain ⟨t, paid, eq⟩ := placed c live here
  exact ⟨t, paid, eq.symm ▸ out⟩

/-- Reloading the saved word does not need a bound on the guest's final 257. -/
theorem recover_placed (h : Backed H m a) (g : SwitchExit H a z.mem)
    (live : z.halted = false) (here : Guest.Placed P z.pc (image recover)) :
    ∃ t, Paid P recover (H+1) (bits (m 257)) recoverWrites z t ∧ t.mem 257 = m 257 ∧
      (∀ j, 258 ≤ j → t.mem j = z.mem j) ∧ t.mem 217 = z.mem 217 ∧ t.mem 225 = z.mem 225 ∧
      ∀ {n} {x : Coeff n}, Resident (H+1) x z.mem → Returned H m x t.mem := by
  obtain ⟨_, c, out⟩ := recover_checked (W := win (H+1) (bits (m 257))) h.high
    (Nat.lt_succ_self _) (g.cursor.trans h.cursor) (by rw [g.cell h]; exact le_rfl)
  obtain ⟨t, paid, eq⟩ := placed c live here
  have load : t.mem 257 = z.mem H := eq.symm ▸ out
  exact ⟨t, paid, load.trans (g.cell h), fun _ _ => paid.frame _ (by simp [recoverWrites]; omega),
    paid.frame _ (by decide), paid.frame _ (by decide), fun row => g.result h row paid.frame load⟩

#print axioms backup
#print axioms recover
#print axioms backup_runs
#print axioms recover_runs
#print axioms backup_placed
#print axioms recover_placed
#print axioms recover_log

end CVPRelease.TurnStack
