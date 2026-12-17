import ExactCVP.ReleaseMeter
import ExactCVP.Base
import Mathlib

/-!
# Two returning integer gates for the release meter

Cells 200 through 205 contain n, h, q, u, v and the measured pair count.
Cell 206 points at the measured aggregate tile count, anywhere above the bank
and its control cell. Only the positive arm of the second gate needs it.
Cells 210 and 211 return the two bits. Cell 212 carries the signed balance.
A caller may reuse all the temporary registers between the two gates.
-/

namespace CVPRelease.BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)

/-- Each round doubles the accumulator, then decrements the exponent. -/
def doubleOps : Ops :=
  [.add r[22] r[22] r[22], .sub r[21] r[21] r[20]]

def powerLoop : Text := .whilePos r[21] (block doubleOps)

/-- Prepare 2^(n - hot) with the accumulator initially equal to one. -/
def limitInit : Ops :=
  [.ediv r[23] r[200] r[202], .sub r[21] r[200] r[23],
   .const r[20] 1, .const r[22] 1]

def balanceOps : Ops :=
  [.const r[24] 512, .mul r[25] r[24] r[22],
   .add r[26] r[203] r[204], .add r[26] r[26] r[205],
   .sub r[212] r[25] r[26], .sub r[27] r[26] r[25]]

/-- Return one on a nonpositive signed difference, including equality. -/
def nonposBit (d : Fin 256) : Text :=
  .ifPos r[27] (.atom (.const d 0)) (.atom (.const d 1))

def firstGate : Text :=
  .seq (block limitInit) (.seq powerLoop
    (.seq (block balanceOps) (nonposBit r[210])))

/-- The second countdown starts at 3b - floor(b/h). -/
def tileInit : Ops :=
  [.const r[24] 10, .ediv r[23] r[200] r[24], .ediv r[28] r[23] r[201],
   .const r[24] 3, .mul r[21] r[24] r[23], .sub r[21] r[21] r[28],
   .const r[20] 1, .const r[22] 1]

def quotaOps : Ops :=
  [.ediv r[28] r[212] r[22], .load r[29] r[206], .sub r[27] r[29] r[28]]

def checkTiles : Text :=
  .seq (block tileInit) (.seq powerLoop
    (.seq (block quotaOps) (nonposBit r[211])))

/-- On a failed first bit, only the zero assignment and control execute. -/
def secondGate : Text := .ifPos r[210] checkTiles (.atom (.const r[211] 0))

def gate : Text := .seq firstGate secondGate

theorem first_clean : coinFree (lowered firstGate) = true := rfl
theorem second_clean : coinFree (lowered secondGate) = true := rfl
theorem gate_clean : coinFree (lowered gate) = true := rfl

#print axioms firstGate
#print axioms secondGate
#print axioms gate

end CVPRelease.BudgetGate
