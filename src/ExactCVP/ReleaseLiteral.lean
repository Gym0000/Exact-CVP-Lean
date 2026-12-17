import ExactCVP.ReleaseC5Completion
import RSA.Machine.Primitives.Literal

/-! Register-literal spelling of the unchanged C5 program.
The proof at the end compares the entire text in the kernel. -/
namespace CVPRelease.C5Text
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit RSA.Machine.Primitives

namespace Euclid
def updateRows : Ops := [
  .ediv r[36] r[33] r[30], .emod r[37] r[33] r[30],
  .mul r[38] r[36] r[31], .sub r[38] r[34] r[38], .mul r[39] r[36] r[32], .sub r[39] r[35] r[39],
  .add r[33] r[30] r[40], .add r[34] r[31] r[40], .add r[35] r[32] r[40],
  .add r[30] r[37] r[40], .add r[31] r[38] r[40], .add r[32] r[39] r[40]]
def code : Text := .whilePos r[30] (block updateRows)
end Euclid

namespace Bezout
def tests : Ops := [.const r[40] 0, .sub r[36] r[40] r[20], .sub r[37] r[40] r[21]]
def signCode (test dst : Fin 256) : Text :=
  .ifPos test (block [.const dst (-1)]) (block [.const dst 1])
def initRows : Ops := [.mul r[30] r[20] r[41], .mul r[33] r[21] r[42], .const r[31] 1, .const r[32] 0,
  .const r[34] 0, .const r[35] 1]
def finish : Ops := [.mul r[34] r[34] r[41], .mul r[35] r[35] r[42]]
def code : Text := .seq (block tests) (.seq (signCode r[36] r[41]) (.seq (signCode r[37] r[42])
  (.seq (block initRows) (.seq Euclid.code (block finish)))))
end Bezout

namespace StridedFill
def ops : Ops := [.sub r[73] r[73] r[74], .mul r[75] r[73] r[71], .add r[75] r[70] r[75], .store r[75] r[72]]
def code : Text := .whilePos r[73] (block ops)
end StridedFill

namespace Identity
def zeroSetup : Ops := [.const r[74] 1, .const r[72] 0, .add r[70] r[52] r[72], .const r[71] 1, .mul r[73] r[50] r[50]]
def diagonalSetup : Ops := [.add r[73] r[50] r[72], .add r[71] r[50] r[74], .const r[72] 1]
def code : Text := .seq (block zeroSetup) (.seq StridedFill.code (.seq (block diagonalSetup) StridedFill.code))
end Identity

namespace ColumnPair
def ops : Ops := [.load r[63] r[61], .load r[64] r[62], .mul r[65] r[63] r[43], .mul r[66] r[64] r[44],
  .add r[65] r[65] r[66], .mul r[66] r[64] r[34], .mul r[67] r[63] r[35], .sub r[66] r[66] r[67], .store r[61] r[65], .store r[62] r[66]]
end ColumnPair

namespace Columns
def locate : Ops := [.sub r[60] r[60] r[56], .mul r[61] r[60] r[50], .add r[61] r[52] r[61], .add r[62] r[61] r[54]]
def body : Text := .seq (block locate) (block ColumnPair.ops)
def code : Text := .whilePos r[60] body
end Columns

namespace CompletionStep
def prepare : Ops := [.ediv r[43] r[20] r[33], .ediv r[44] r[21] r[33], .sub r[60] r[50] r[50], .add r[20] r[33] r[60], .add r[60] r[50] r[60]]
def code : Text := .seq Bezout.code (.seq (block prepare) Columns.code)
end CompletionStep

namespace Completion
def readHead : Ops := [.load r[21] r[51], .const r[57] 0, .sub r[58] r[57] r[21]]
def commitHead : Ops := [.store r[52] r[59], .mul r[20] r[21] r[59], .const r[54] 1, .const r[56] 1, .sub r[55] r[50] r[56]]
def start : Text := .seq Identity.code (.seq (block readHead) (.seq (Bezout.signCode r[58] r[59]) (block commitHead)))
end Completion

namespace Completion
def probe : Ops := [.add r[59] r[51] r[54], .load r[21] r[59], .mul r[58] r[21] r[21]]
def advance : Ops := [.add r[54] r[54] r[56], .sub r[55] r[55] r[56]]
def act : Text := .ifPos r[58] CompletionStep.code .skip
def body : Text := .seq (block probe) (.seq act (block advance))
def loopCode : Text := .whilePos r[55] body
end Completion

namespace Completion
def code : Text := .ifPos r[50] (.seq start loopCode) .skip
end Completion

def code := Completion.code

theorem agrees : code = LinftySVP.Layered.Main.Impl.ReduceBasis.Completion.code := rfl

end CVPRelease.C5Text
