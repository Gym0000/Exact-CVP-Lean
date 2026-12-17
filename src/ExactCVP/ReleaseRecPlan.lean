import ExactCVP.ReleaseAuxReader
import ExactCVP.ReleaseTableRows

/-!
# Bottom-up construction of all suffix rows with conditional finite tapes

The only effect is a request for a specified number of fair bits. Each
level runs the next level once, then uses its concrete list for the
whole current table. There is no external row, sampler or scale oracle.
-/
namespace CVPRelease.RecPlan
open CVP CVP.IntegerAveraging RationalChart

abbrev SupplyBits (M : Type → Type) := (L : ℕ) → M (Front.Bits L)

variable {M : Type → Type} [Monad M] (bits : SupplyBits M) {p m : ℕ}

/-- Internal levels have no shear. An observed empty child supplies a
zero mark, an allowed failure case that consumes no mark bits. -/
def emit (A : Spec.Basis p m) (t : Fin p → ℚ) (v target : ℚ) (n b : ℕ)
    (child : List (Vec (m-(Projector.step A v n).cut.val))) : M (List (Vec m)) :=
  let z := Projector.step A v n
  let j := 24 * Regime.logarithm n * z.index - 1
  let w := Regime.pad n
  let reader := AuxReader.erase p m A z.cut.val (Nat.le_of_lt_succ z.cut.isLt)
    t v n z.index (j+1) child
  let L := TableRows.tapeBits m j w reader.bits (Cover.repetitions m w b)
  TableRows.buildAt A t target n j w b reader.sample <$> bits L

/-- Fuel is a uniform rank bound. An exhausted recursion returns the
empty table. This case is unreachable at the public setting. -/
def grow (n b : ℕ) : (fuel : ℕ) → {m : ℕ} → (A : Spec.Basis p m) →
    (Fin p → ℚ) → (v : ℚ) → M (List (Vec (m-(Projector.step A v n).cut.val)))
  | 0, _, _, _, _ => pure []
  | fuel+1, _, A, t, v =>
    let z := Projector.step A v n
    match z.variance with
    | none => pure [fun _ => 0]
    | some u =>
      let P := Projector.image A z.cut.val
      let x := projectOff A z.cut.val t
      let target := Pick.qSq v n z.index
      grow n b fuel P x u >>= emit bits P x u target n b

def build (n b : ℕ) (A : Spec.Basis p m) (t : Fin p → ℚ) (v : ℚ) :=
  grow bits n b (m+1) A t v

noncomputable def fair : SupplyBits PMF := fun L => Poisson.uniform (Front.Bits L)

end CVPRelease.RecPlan
