import ExactCVP.ReleaseSpineBudgetUniform
import ExactCVP.ReleaseSpineBudgetReport
import ExactCVP.ReleaseSpineBudgetTransfer
import ExactCVP.ReleaseSpineBudgetUnreduced

/-! # Dependency checks on computations and prices -/

namespace CVPRelease.SpineBudget

#print axioms Spine.plan
#print axioms SpineRAM.readBackwards
#print axioms SpineLaw.edges
#print axioms SpineLaw.recorded
#print axioms SpineLaw.joint
#print axioms ForestCost.capture
#print axioms ForestCost.observe
#print axioms ForestArgs.emitArgs
#print axioms ForestArgs.listArgs
#print axioms ForestArgs.text
#print axioms ForestLoop.program
#print axioms ForestInput.raw
#print axioms GridSolve.allowed
#print axioms Edge
#print axioms Site
#print axioms Sites
#print axioms residual
#print axioms rowLimit
#print axioms emitted
#print axioms original
#print axioms items
#print axioms volume
#print axioms auxVolume
#print axioms listVolume
#print axioms recordLimit
#print axioms treeLimit
#print axioms scans
#print axioms words
#print axioms localRank
#print axioms root
#print axioms request
#print axioms measure
#print axioms budget
#print axioms envelope
#print axioms direct
#print axioms heated
#print axioms levelLimit
#print axioms fieldLimit
#print axioms increment
#print axioms coefficients
#print axioms markLimit
#print axioms tapeUnit
#print axioms auxTape
#print axioms auxBits
#print axioms rootMark
#print axioms rootTape
#print axioms requestBits
#print axioms Site.price
#print axioms scale
#print axioms branch
#print axioms control
#print axioms controller
#print axioms backwards
#print axioms charge
#print axioms perItem
#print axioms basis
#print axioms blocks
#print axioms log
#print axioms draw
#print axioms flat
#print axioms forestWidth
#print axioms Boundary.entry
#print axioms Boundary.diagonal

-- Upstream specification, followed by the proof for our integer evaluator.
#print axioms ForestLoop.price
#print axioms Site.price_eq

end CVPRelease.SpineBudget
