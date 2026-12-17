import ExactCVP.ReleaseHotFramesRequests

/-! # Small deterministic test slots that clobber the caller bank -/
namespace CVPRelease.HotFrames

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TurnStack
open Spill (Reg Checked)
open Spec (Coeff)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open scoped RSA.Machine.Primitives

open LinftySVP.Algorithm.Structured (Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)

namespace Boundary

/-- Overwrite 257 temporarily and leave junk in both saved banks and 225. -/
def dirty : Ops :=
  [.const r[20] 257, .load r[21] r[20], .const r[22] (-7), .store r[20] r[22],
   .store r[20] r[21], .const r[157] (-7), .const r[158] (-7), .const r[159] (-7),
   .const r[232] (-7), .const r[241] (-7), .const r[225] (-7)]

def dirtySet : Finset ℕ := {20,21,22,157,158,159,225,232,241,257}

def reply (full : Bool) : Ops :=
  [.const r[20] 0, .add r[218] r[212] r[20], .const r[41] (if full then 1 else 0),
   .add r[248] r[212] r[41], .const r[212] (-7)] ++
    if full then [.store r[218] r[22]] else []

def replySet (D : ℕ) : Finset ℕ := {20,41,212,218,248,D}

def probe (full : Bool) : Slot := fun _ => image (dirty ++ reply full)
def list (full : Bool) : Rows 1 := if full then [fun _ => -7] else []

variable {D H k : ℕ} {u v : Memory} {P : Program} {a : State}

theorem dirty_checked (lo : 265 ≤ D) (le : D ≤ H) (link : u 257 = ((D-k : ℕ) : ℤ)) :
    ∃ v, Checked (win H 9) dirty u v dirtySet ∧
      v 257 = u 257 ∧ v 22 = -7 ∧ v 225 = -7 ∧ v 158 = -7 ∧ v 241 = -7 := by
  have ptr : bits (u 257) ≤ ((win H 9).env 0).width := by
    rw [link]
    exact address_word (by change D-k ≤ H; omega)
  have big : bits (257 : ℤ) ≤ ((win H 9).env 0).width := address_word (i := 257) (by
    change 257 ≤ H; omega)
  have neg : bits (7 : ℤ) ≤ ((win H 9).env 0).width :=
    data_word (w := win H 9) (by change bits (7 : ℤ) ≤ 9; decide)
  refine ⟨_, ⟨?_, ?_, rfl⟩, ?_⟩
  · simp [dirty, safeBlock, safeOp, lower, Op.instruction, Op.eval, Finsupp.update_apply,
      memoryAddresses, operands, ptr, neg, big]
    simp [win]
    omega
  · simp [dirty, writesIn, lower, Op.writeAddress, Op.eval, Finsupp.update_apply, dirtySet]
  · simp [dirty, evalBlock, lower, Op.eval, Finsupp.update_apply]

theorem reply_checked (full : Bool) (entry : Entry D u) (val : u 22 = -7)
    (room : D + (list full).length + k ≤ H) :
    ∃ v, Checked (win H 9) (reply full) u v (replySet D) ∧
      Protected D u v ∧ ArrayAt D H k (list full) v ∧ v 212 = -7 := by
  have lo := entry.high
  have ptr := entry.cursor
  have addr : bits (u 212) ≤ ((win H 9).env 0).width := by
    rw [ptr]; exact address_word (by change D ≤ H; omega)
  have neg : bits (7 : ℤ) ≤ ((win H 9).env 0).width :=
    data_word (w := win H 9) (by change bits (7 : ℤ) ≤ 9; decide)
  have tiny : 1 ≤ ((win H 9).env 0).width := by change 1 ≤ 9 + _ + 2; omega
  have safe : safeBlock (win H 9) (reply full) u := by
    cases full <;> simp [list] at room <;>
      simp [reply, safeBlock, safeOp, lower, Op.instruction, Op.eval, Finsupp.update_apply,
        memoryAddresses, operands, val, neg, addr, tiny] <;>
      simp [ptr, win] <;> omega
  let v := evalBlock (reply full) u
  have cert : Checked (win H 9) (reply full) u v (replySet D) := by
    refine ⟨safe, ?_, rfl⟩
    cases full <;> simp [reply, writesIn, lower, Op.writeAddress, Op.eval,
      Finsupp.update_apply, ptr, replySet]
  have preserved : Protected D u v := by
    constructor
    · exact cert.frame _ (by simp [replySet]; omega)
    · exact fun i l h => cert.frame i (by simp [replySet]; omega)
  have ports : v 218 = (D : ℤ) ∧ v 41 = ((list full).length : ℤ) ∧
      v 248 = ((D + (list full).length : ℕ) : ℤ) ∧ v 212 = -7 := by
    have a : 218 ≠ D := by omega
    have b : 41 ≠ D := by omega
    have c : 248 ≠ D := by omega
    have d : 212 ≠ D := by omega
    cases full <;> simp [v, reply, list, evalBlock, lower, Op.eval, Finsupp.update_apply,
      ptr, a, b, c, d]
  have eq : base v = D := by rw [base, ports.1, Int.toNat_natCast]
  have stop : free v = D + (list full).length := by
    rw [free, ports.2.2.1, Int.toNat_natCast]
  refine ⟨v, cert, preserved, ⟨ports.2.1, by rw [eq]; exact ports.1,
    by rw [stop]; exact ports.2.2.1, eq.ge, by rw [stop, eq, Nat.mul_one],
    by rw [stop]; exact room, ?_, ?_⟩, ports.2.2.2⟩
  · rw [eq]
    intro i j
    cases full
    · exact Fin.elim0 i
    · have ix : i.val = 0 := by have : i.val < 1 := i.isLt; omega
      have iz : i = ⟨0, by decide⟩ := Fin.ext ix
      subst i
      simp [v, reply, list, evalBlock, lower, Op.eval, Finsupp.update_apply, ptr, val]
  · rw [stop]
    intro i hi
    by_cases h : i = D
    · subst i
      cases full
      · simp [v, reply, evalBlock, lower, Op.eval, Finsupp.update_apply, entry.clean D le_rfl,
          show D ≠ 20 by omega, show D ≠ 41 by omega, show D ≠ 212 by omega,
          show D ≠ 218 by omega, show D ≠ 248 by omega]
      · simp [list] at hi
    · exact (cert.frame i (by simp [replySet]; omega)).trans (entry.clean _ (by omega))

end Boundary

end CVPRelease.HotFrames
