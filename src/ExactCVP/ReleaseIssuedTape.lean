import ExactCVP.ReleaseIssuedAsk

/-! # A concrete positive-rank tape that actually requests a call -/

namespace CVPRelease.Issued.Boundary

open LinftySVP.Algorithm (Memory State init)
open MatVec (Mat)
open Spec (Basis)
open RSA.RAM.Lib.Compose (apart_disjoint)

/-- Both bins have width zero, the residue is zero and the sign is negative. -/
def tape : NetTape.Tape 1 0 := fun i => decide (i.val = 33)
def request : NetTape.Call 1 1 := ⟨1, 1, -1⟩

theorem prepared : NetTape.prepare (1 : Basis 1 1) 0 tape = .ask request := by
  have raw : Residue.paddedDraw 1 65536 0 1 (fun _ => false) = 0 := by
    funext i
    apply ZMod.val_injective
    rw [ResidueRAM.padded_val]
    have ok : ResidueRAM.accepted (n := 1) (H := 0) 65536 (fun _ => false) = 0 := by decide
    rw [ok, Nat.zero_div, Nat.zero_mod]
    rfl
  have residue : (NetTape.unpack 1 0 tape).2.2.2.1 = fun _ => false := by
    funext i
    fin_cases i <;> rfl
  unfold NetTape.prepare NetTape.atBins
  dsimp only
  rw [ite_eq_left (by decide)]
  change NetTape.forModulus (1 : Basis 1 1) 0 0 65536 (NetTape.unpack 1 0 tape).2.2.2.1
    (NetTape.unpack 1 0 tape).2.2.2.2 = _
  rw [NetTape.forModulus, residue, raw, NetTape.request_zero _ (by decide)]
  rfl

theorem full : LinearIndependent ℚ (1 : Basis 1 1).col := by
  apply Matrix.linearIndependent_cols_of_det_ne_zero
  simp

def drawWindow := DenomRAM.window 294 70

theorem drawLayout : MovePlan.Layout drawWindow 258 292 293 1 0 :=
  ⟨by decide,by decide,by decide,by decide,by decide⟩

theorem askLayout : Layout 257 293 294 298 1 1 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    apart_disjoint (.inl (by decide)),apart_disjoint (.inl (by decide))⟩

/-- The query registers and left array are live through the draw. The
matrix payload and signed multiplier are both absent at this point. -/
noncomputable def before : State :=
  let z : Memory := 0
  let f := (((z.update 200 258).update 201 34).update 210 1).update 211 0
  let g := ((f.update 212 258).update 225 292).update 226 293
  let h := (((g.update 230 1).update 231 1).update 232 257).update 233 293
  init (((h.update 234 294).update 235 1).update 257 1)

theorem before_spec :
    MoveDraw.Start before.mem 258 292 293 1 0 ∧ QueryRAM.Args 257 293 294 1 1 1 before.mem ∧
    Edge.TableAt before.mem 257 (1 : Mat 1 1) ∧ Guest.Clean 298 before.mem := by
  have len : NetTape.length 1 0 = 34 := by decide
  unfold before
  dsimp only
  refine ⟨⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals simp [init, FasterSVP.RAM.init, Finsupp.update_apply, len]
  · intro i j
    fin_cases i
    fin_cases j
    simp [Finsupp.update_apply]
  · intro i hi
    repeat rw [Finsupp.update_apply, ite_eq_right (by omega)]
    simp [show 200 ≠ i by omega]

#print axioms tape
#print axioms prepared
#print axioms before_spec

end CVPRelease.Issued.Boundary
