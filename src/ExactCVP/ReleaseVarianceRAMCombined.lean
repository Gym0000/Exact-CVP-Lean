import ExactCVP.ReleaseVarianceRAMHandoff

/-! # Optional direct composition with the physical reverse sampler -/

namespace CVPRelease.VarianceRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits tapeBound)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

open IntegerReverse (tapeBits)
open CVP.BinaryFiber CVPBase RationalChart LevelReuse

/-- There is no adapter code between preparation and the reverse scan. -/
def combined : Text := .seq text ReverseRAM.text

theorem combined_clean : coinFree (lowered combined) = true :=
  coinFree_seq text_clean ReverseRAM.text_clean

theorem combined_size : (lowered combined).size = 493 := rfl

variable {d r D k p J H G Y : ℕ} {m : Memory} {a : Bases} {b : ReverseRAM.Bases}
  {B : Spec.Basis D (15*d+r)} {M : Maps (15*d) r} {hk : k ≤ 15*d+r}
  {t : Fin D → ℚ} {Q : ℚ} {y : Fin (15*d+r-k) → ℤ}
  {tape : Scalar.Tape (tapeBits k (RationalReader.width B hk J Q) p)}

/-- The input field estimates for the two sample-center quantities may
be chosen independently of the raw variance fields. -/
def reverseWidth (G H : ℕ) := max G (rawWidth H)

def jointWindow (a : Bases) (b : ReverseRAM.Bases) (n k w p H G Y : ℕ) : Window :=
  let U := window a k H p
  let V := ReverseRAM.window b n k w p (reverseWidth G H) Y
  ⟨258, max U.hi V.hi, max U.width V.width, Nat.le_refl _⟩

/-- A bound on the computed maximum supplies the width part of the reverse
sampler's numeric contract. Only the center data need external field estimates. -/
theorem reverse_bounds (full : LinearIndependent ℚ B.col) (hq : 0 < Q) (hp : 1 ≤ p)
    (target : ∀ i : Fin k, Spine.Fits G (gsCoordinate (levelMatrix B M J) (i.castLE hk) t))
    (coeff : ∀ i : Fin k, ∀ j, i.castLE hk < j →
      Spine.Fits G (gsCoeff (levelMatrix B M J) (i.castLE hk) j))
    (suffix : ∀ i, (y i).natAbs.size ≤ Y)
    (done : Prepared (levelWidthSq B M J hk Q) b.qs (RationalReader.width B hk J Q) p m)
    (bound : RationalReader.width B hk J Q ≤ rawWidth H) :
    ReverseRAM.Bounds (request B M J hk t Q y p tape) (reverseWidth G H) Y := by
  refine ⟨⟨?_, ?_, levelWidthSq_pos B M J full hk hq, ?_⟩, suffix, hp, done.enough⟩
  · intro i
    exact CenterBits.fits_iff.mpr ((CenterBits.fits_iff.mp (target i)).trans (le_max_left ..))
  · intro i j lt
    exact CenterBits.fits_iff.mpr ((CenterBits.fits_iff.mp (coeff i j lt)).trans (le_max_left ..))
  · intro i
    exact CenterBits.fits_iff.mpr (((done.enough i).trans bound).trans (le_max_right ..))

/-- End-to-end physical composition for all tapes, including rejection exhaustion. -/
theorem combined_run (full : LinearIndependent ℚ B.col) (sep : Separate a k)
    (h : Input (fields (prepare B t) M J hk Q) a p m)
    (fit : (fields (prepare B t) M J hk Q).fieldBits ≤ H) (eq : a.qs = b.qs)
    (safe : Protected b (15*d+r) k (RationalReader.width B hk J Q) p)
    (wait : Waiting (request B M J hk t Q y p tape) b m)
    (hq : 0 < Q) (hp : 1 ≤ p)
    (target : ∀ i : Fin k, Spine.Fits G (gsCoordinate (levelMatrix B M J) (i.castLE hk) t))
    (coeff : ∀ i : Fin k, ∀ j, i.castLE hk < j →
      Spine.Fits G (gsCoeff (levelMatrix B M J) (i.castLE hk) j))
    (suffix : ∀ i, (y i).natAbs.size ≤ Y) :
    let R := request B M J hk t Q y p tape
    let F := reverseWidth G H
    let W := jointWindow a b (15*d+r) k (RationalReader.width B hk J Q) p H G Y
    Runs W combined m (ticks k H + ReverseRAM.ticks (15*d+r) k F Y p)
      (writes a.qs k ∪ ReverseRAM.writes b.vec k) (ReverseRAM.Result R b F Y) := by
  intro R F W
  have l := tight sep H p
  have v := ReverseRAM.tight safe.toSeparate F Y
  have first : Layout W a k H p :=
    ⟨sep, l.dEnd.trans (le_max_left ..), l.eEnd.trans (le_max_left ..),
      l.deltaEnd.trans (le_max_left ..), l.qsEnd.trans (le_max_left ..), le_max_left ..⟩
  have last : ReverseRAM.Layout W b (15*d+r) k (RationalReader.width B hk J Q) p F Y :=
    ⟨safe.toSeparate, v.rowsEnd.trans (le_max_right ..), v.vecEnd.trans (le_max_right ..),
      v.qsEnd.trans (le_max_right ..), v.srcEnd.trans (le_max_right ..), le_max_right ..⟩
  apply (handoff full first h fit eq safe wait).seq
  rintro u _ ⟨entry, _, done, bound⟩
  exact ReverseRAM.runs last
    (reverse_bounds (b := b) full hq hp target coeff suffix done bound) entry

#print axioms combined
#print axioms jointWindow
#print axioms reverse_bounds
#print axioms combined_run

end CVPRelease.VarianceRAM
