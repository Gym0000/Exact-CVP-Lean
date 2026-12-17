import ExactCVP.ReleaseCleanSetupLimit

/-! # The single conditional update and its complete write prefix -/

namespace CVPRelease.CleanSetup

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU,
  run → execute, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open Spec (Basis Coeff)
open Represent (Scaled Phase phase_run)
open CleanList (representatives)
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

variable {D : Descriptor} {m n u w L k : ℕ} {W : Window}
  {X : IntTable m n} {V : Fin m → ℤ} {xs : List (Coeff n)}
  {A : Basis m n} {t : Fin m → ℚ} {v y : Mem} {s z : CPU} {P : Prog}

def Adjusted (D : Descriptor) (u : ℕ) (v : Mem) :=
  v 130 = ((limited D u).a : ℤ) ∧ v 131 = ((limited D u).d : ℤ)

private def GateState (D : Descriptor) (u j : ℕ) (v : Mem) :=
  (j = 0 ∧ v 22 ≤ 0 ∧ Adjusted D u v) ∨
    (j = 1 ∧ u.size < exponent D ∧ 0 < v 22 ∧ v 21 = (u.size : ℤ))

theorem limit_loop (room : 256 < W.hi) (count : u ≤ W.hi)
    (va : v 130 = (D.a : ℤ)) (vd : v 131 = (D.d : ℤ)) (vs : v 21 = (u.size : ℤ))
    (diff : v 22 = difference D u) (width : bitCount (v 22) ≤ (W.env 0).width) :
    Runs W limitLoop v 10 limitRegs (Adjusted D u) := by
  let I := fun j y => GateState D u j y ∧ bitCount (y 22) ≤ (W.env 0).width
  let k := if u.size < exponent D then 1 else 0
  have pos : 0 < v 22 ↔ u.size < exponent D := by
    rw [diff, difference, exponent]
    omega
  have init : I k v := by
    refine ⟨?_, width⟩
    by_cases h : u.size < exponent D
    · exact .inr ⟨ite_eq_left h, h, pos.mpr h, vs⟩
    · exact .inl ⟨ite_eq_right h, le_of_not_gt (mt pos.mp h), by
        simp only [Adjusted, limited, ite_eq_right h, va, vd, and_self]⟩
  have loop : Runs W limitLoop v (k*(4+3)+3) limitRegs (Adjusted D u) := by
    apply Runs.whilePos (I := I) room (by decide) init
    · rintro j b ⟨st, wide⟩
      change (0 < b 22 ↔ j ≠ 0) ∧ _
      refine ⟨?_, wide⟩
      unfold GateState at st
      omega
    · rintro j b ⟨(⟨bad, _⟩ | ⟨eq, take, _, bs⟩), _⟩
      · omega
      have wo : bitCount (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
      have wz : bitCount (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
      have ws : addrBits u.size ≤ (W.env 0).width := address_word ((Setup.size_self u).trans count)
      refine Runs.block limitOps ?_ ?_ ?_
      · simp [limitOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, operands,
          memoryAddresses, Finsupp.update_apply, bs, wo, ws, wz]
        omega
      · simp [limitOps, writesIn, Named.Op.lower, opWrite, limitRegs, mem_rg]
      · have zero : j = 0 := by omega
        refine ⟨.inl ⟨zero, ?_, ?_⟩, ?_⟩ <;>
          simp [limitOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply,
            show ctl = 256 from rfl, Adjusted, limited, take, bs, wz]
    · rintro b ⟨(⟨_, _, out⟩ | ⟨bad, _⟩), _⟩
      · simpa [Adjusted, Finsupp.update_apply, show ctl = 256 from rfl] using out
      · omega
  exact loop.mono (Finset.Subset.refl _) (by unfold k; split <;> decide) (fun _ _ h => h)

theorem limit_regs (room : 256 < W.hi) (count : u ≤ W.hi)
    (wide : gateWidth D u ≤ W.width) (a : Args D u m n v) :
    Runs W limitText v (limitTicks u) limitRegs (Adjusted D u) := by
  have large : 2 ≤ (W.env 0).width := by simp [Window.env]
  have wu : u.size ≤ (W.env 0).width := address_word count
  have steps : Runs W limitText v (limitTicks u)
      (({20,23} : Finset ℕ) ∪ (Setup.loopWrites ∪ ({22} ∪ limitRegs))) (Adjusted D u) := by
    apply (size_start room count a.count).seq
    intro b fb init
    apply (Setup.size_run room large wu init).seq
    intro c fc sz
    have old := fb.union_trans fc
    have va := (old 130 (by decide)).trans a.a
    have vd := (old 131 (by decide)).trans a.d
    apply (test_run room wide va vd sz).seq
    rintro g fg ⟨diff, bits⟩
    exact limit_loop room count ((fg 130 (by decide)).trans va) ((fg 131 (by decide)).trans vd)
      ((fg 21 (by decide)).trans sz) diff bits
  exact steps.mono (by decide) le_rfl (fun _ _ h => h)

theorem limit_away {i : ℕ} (hi : 256 < i) : i ∉ limitRegs := by
  simp only [limitRegs, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem limit_run (h : High D xs.length m n) (bound : nextFree D xs.length n ≤ W.hi)
    (wide : gateWidth D xs.length ≤ W.width) (input : Input D X V xs v) :
    Runs W limitText v (limitTicks xs.length) limitRegs (Input (limited D xs.length) X V xs) := by
  have l := h.original bound
  apply (limit_regs l.score.room l.parity.win.keys.count wide input.args).result
  rintro b fr ⟨a, d⟩
  have hx := h.xHigh
  have hv := h.vHigh
  have hs := h.sHigh
  have r := input.args
  refine ⟨⟨(fr 120 (by decide)).trans r.rows, (fr 121 (by decide)).trans r.cols,
    (fr 122 (by decide)).trans r.matrix, (fr 123 (by decide)).trans r.target,
    (fr 102 (by decide)).trans r.source, (fr 107 (by decide)).trans r.count, a, d,
    (fr 132 (by decide)).trans r.e, (fr 133 (by decide)).trans r.b,
    (fr 134 (by decide)).trans r.q, (fr 135 (by decide)).trans r.free⟩, ?_, ?_, ?_⟩
  · intro i j
    exact (fr _ (limit_away (by simp only [limited]; omega))).trans (input.matrix i j)
  · intro i
    exact (fr _ (limit_away (by simp only [limited]; omega))).trans (input.target i)
  · intro i j
    exact (fr _ (limit_away (by simp only [limited]; omega))).trans (input.source i j)

#print axioms limit_loop
#print axioms limit_run

end CVPRelease.CleanSetup
