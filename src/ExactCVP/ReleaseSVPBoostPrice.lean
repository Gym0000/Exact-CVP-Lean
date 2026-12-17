import ExactCVP.ReleaseSVPBoostRestart

/-!
# Executable price of a relocated block

Use the logarithm-based width from ShortBits to evaluate the host charge.
The following identities recover the full decoder and structured-window
prices, including the initial install journal and absolute jump targets.
-/

namespace CVPRelease.SVPBoost

open ShortBits (width cap)
open LinftySVP.Algorithm (addressBits)

def blockPrice (F pc : ℕ) : ℕ :=
  let a := width (max F pc)
  let w := 0 + a + 2 + 1
  1 + 3*a + w*w

def callPrice (F p pc size l T : ℕ) : ℕ :=
  let a := width F
  let c := cap l
  let setup := 17 + width p + width l + (25 + (width l + 1) * (width l + 1))
  let install := 308*(l+1)*(1+a+width (pc+2))
  let xs := List.range (l+1)
  let b := Simulation.boundary (pc+17) size
  let n := xs.length+(T+1)
  let journal := (xs.map fun i => width (Guest.data F i) + 1).foldr Nat.add 0
  let sim := journal + 64*T + (T+1)*(4096*(1+a+width b+width n))
  let cleanup := 224*((1+min c n)*(1+a+width b)+T+1) +
    201*((n+1)*(1+a+width n+width (b+20)))
  let gate := 275*((1+c)*(1+a+width (Tags.gatePC pc size))) + 6*T
  let w := c+5*a+6
  setup + install + (201*sim + cleanup) + gate + (1+3*a+w*w+7)*(22*c+18)

theorem blockPrice_eq (F pc : ℕ) : blockPrice F pc = (Parse.window F 0).unit pc := by
  simp only [blockPrice, ShortBits.width_eq, LinftySVP.Layered.Main.Window.unit,
    LinftySVP.Layered.Main.Window.env, LinftySVP.Layered.price, Parse.window, sq]
  rfl

theorem callPrice_eq (F p pc size l T : ℕ) :
    callPrice F p pc size l T = Decode.price F p pc size l T := by
  simp only [callPrice, ShortBits.width_eq, Decode.price, Decode.overhead, Decode.fuel, Tags.price,
    Tags.allowance, VectorCall.price, VectorCall.setupPrice, Export.linkedBudget,
    Export.overhead, Invoke.allowance, Guest.logBits, Simulation.price, sq]
  rfl

#print axioms blockPrice
#print axioms callPrice
#print axioms blockPrice_eq
#print axioms callPrice_eq

end CVPRelease.SVPBoost
