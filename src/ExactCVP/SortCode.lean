import ExactCVP.Base
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

/- The shared prologue sets the accumulator, unit and countdown in 20,21,22.
   The loop bodies only need 23,24,25 as additional scratch. -/
def sortInit (n : Fin 256) : Text := block
  [.const r[20] 0, .const r[21] 1, .add r[22] n r[20]]

def sortLoop (n : Fin 256) (ops : Ops) : Text :=
  .seq (sortInit n) (.whilePos r[22] (block ops))

def sortZeroOps : Ops :=
  [.sub r[22] r[22] r[21], .add r[23] r[221] r[22], .store r[23] r[20]]

def sortCountOps : Ops :=
  [.sub r[23] r[202] r[22], .add r[23] r[220] r[23], .load r[23] r[23],
   .add r[24] r[221] r[23], .load r[25] r[24], .add r[25] r[25] r[21],
   .sub r[22] r[22] r[21], .store r[24] r[25]]

/-- The second row initially stores exclusive right endpoints. -/
def sortEndsOps : Ops :=
  [.sub r[23] r[204] r[22], .add r[23] r[221] r[23], .load r[24] r[23],
   .add r[20] r[20] r[24], .add r[23] r[23] r[204],
   .sub r[22] r[22] r[21], .store r[23] r[20]]

/-- Move the right endpoint to the left, then write the original index there. -/
def sortScatterOps : Ops :=
  [.sub r[22] r[22] r[21], .add r[23] r[220] r[22], .load r[23] r[23],
   .add r[24] r[221] r[204], .add r[23] r[24] r[23], .load r[25] r[23],
   .sub r[25] r[25] r[21], .add r[24] r[24] r[204], .add r[24] r[24] r[25],
   .store r[23] r[25], .store r[24] r[22]]

def sortZeroCode : Text := sortLoop r[204] sortZeroOps
def sortCountCode : Text := sortLoop r[202] sortCountOps
def sortHistCode : Text := .seq sortZeroCode sortCountCode
def sortEndsCode : Text := sortLoop r[204] sortEndsOps
def sortScatterCode : Text := sortLoop r[202] sortScatterOps
def sortCode : Text := .seq sortHistCode (.seq sortEndsCode sortScatterCode)

theorem sort_coinFree : coinFree (lowered sortCode) = true := by rfl

end Pilot.B
