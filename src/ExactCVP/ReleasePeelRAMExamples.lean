import ExactCVP.ReleasePeelRAMFixture

/-! # Concrete order, multiplicity and address calculations -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.PeelRAM
open LayerInit (Source Valid nextSource)

namespace Tests

/-- The repeated values in this clipped burst are two separate occurrences. -/
theorem clipped_value :
    cw (answer burst 5) = [-3,-2,-1,-2,-1] ∧ (answer burst 5).length = 5 ∧
    dest burst 5 = 323 ∧ routes burst 5 = 328 ∧ firstFree burst 5 = 333 := by
  decide

theorem burst_value :
    cw (answer burst 7) = [-3,-2,-1,-2,-1,0] ∧ (answer burst 7).length = 6 ∧
    dest burst 7 = 329 ∧ routes burst 7 = 336 ∧ firstFree burst 7 = 343 := by
  decide

theorem mixed_rows :
    cw ((rows (nextSource mixed)).map Prod.snd) = [4,-4,2] ∧
    (rows (nextSource mixed)).map Prod.fst = [0,0,1] ∧
    (nextSource mixed).p = 336 ∧ (nextSource mixed).src = 324 ∧
    (nextSource mixed).paths = 330 := by
  decide

theorem mixed_value :
    cw (answer mixed 3) = [3,-1] ∧ (answer mixed 3).length = 2 ∧
    dest mixed 3 = 370 ∧ routes mixed 3 = 373 ∧ firstFree mixed 3 = 376 := by
  decide

theorem octet_rows :
    cw ((rows (descend octet 1)).map Prod.snd) = [-7,-3,1,5] ∧
    cw ((rows (descend octet 2)).map Prod.snd) = [-5,3] ∧
    (descend octet 1).p = 362 ∧ (descend octet 2).p = 407 := by
  decide

theorem octet_value :
    cw (answer octet 2) = [-1] ∧ (answer octet 2).length = 1 ∧
    dest octet 2 = 430 ∧ routes octet 2 = 432 ∧ firstFree octet 2 = 434 := by
  decide

#print axioms clipped_value
#print axioms burst_value
#print axioms mixed_rows
#print axioms mixed_value
#print axioms octet_rows
#print axioms octet_value

end Tests
end CVPRelease.PeelRAM
