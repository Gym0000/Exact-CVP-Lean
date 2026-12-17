import ExactCVP.ReleaseReverseRAMArrays

/-!
# The reverse slice of the prepared series reader

The categorical stage supplies one suffix (including on its fallback
branch) and the remaining tape. The RAM stops with the concatenated
coefficients. Applying the existing shear to those words gives exactly
the prepared reader's mark. No table construction or shear is charged
to the reverse stage.
-/

namespace CVPRelease.ReverseRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open ScalarBounds (tapeBound ratBits)
open IntegerReverse (program before tapeBits)

open CVP.BinaryFiber CVPBase RationalChart

variable {d r D k w p H Y : ℕ} {a : Bases} {m : Memory}
  {x : Problem d r D k w p}

/-- The single width scan of SeriesRows covers every binary key.
In this specialization only the field, suffix and precision bounds remain. -/
theorem shared_width (hw : RationalReader.width x.A x.hk x.J x.Q ≤ w)
    (fields : Fields x.matrix x.hk x.t x.q H) (hy : ∀ j, (x.y j).natAbs.size ≤ Y)
    (hp : 1 ≤ p) : Bounds x H Y :=
  ⟨fields, hy, hp, fun j => (RationalReader.enough x.A x.hk x.M x.J x.Q j).trans hw⟩

variable (A : Spec.Basis D (15*d+r)) (hk : k ≤ 15*d+r) (t : Fin D → ℚ)
  (xs : List (Fin (15*d+r-k) → ℤ)) (pos : 0 < xs.length)

/-- This is the reference table used to identify the split point. -/
def seriesTable (V : ℚ) (n : ℕ) :=
  IntegerTable.build (RationalReader.score A t xs.get) pos V (ScalarBounds.bits xs.length+Nat.pow n 3+3)

def seriesLength (V : ℚ) (n J : ℕ) :=
  IntegerTable.bits (seriesTable A t xs pos V n) k (RationalReader.width A hk J V) (Nat.pow n 3)

/-- Reference parameters for the physical reverse stage, with the
same categorical prefix and reverse slice as the prepared leaf. -/
def seriesPart (V : ℚ) (n J : ℕ) (M : Maps (15*d) r)
    (u : Scalar.Tape (seriesLength A hk t xs pos V n J)) :
    Problem d r D k (RationalReader.width A hk J V) (Nat.pow n 3) :=
  let tab := seriesTable A t xs pos V n
  let first := Suffix.tapeBits tab (Nat.pow n 3+2)
  let last := tapeBits k (RationalReader.width A hk J V) (Nat.pow n 3)
  let j := Suffix.draw tab ⟨0, pos⟩ id (r := Nat.pow n 3+2) (Scalar.front first last u)
  ⟨A, M, J, hk, t, V, xs.get j, Scalar.back first last u⟩

/-- Exact comparison on one whole reference tape. Only the chosen
suffix and the tagged reverse slice must actually be resident. -/
theorem series_read (Q : ℚ) (n i J : ℕ) :
    let V := Pick.qSq Q n i
    let R := SeriesRows.prepare A hk t Q n i J xs
    ∃ e : seriesLength A hk t xs pos V n J = R.count,
      ∀ M u (a : Bases) H Y (m : Memory), Result (seriesPart A hk t xs pos V n J M u) a H Y m →
        Shear.applyT M J (fun j => m (a.vec+j.val)) = R.read M (Scalar.reindex e u) := by
  intro V R
  unfold R SeriesRows.prepare
  rw [dite_eq_left pos]
  refine ⟨rfl, fun M u a H Y m out => ?_⟩
  rw [funext (CenterRAM.coord_fields.mp out.words)]
  rfl

#print axioms seriesTable
#print axioms seriesLength
#print axioms seriesPart
#print axioms shared_width
#print axioms series_read

end CVPRelease.ReverseRAM
