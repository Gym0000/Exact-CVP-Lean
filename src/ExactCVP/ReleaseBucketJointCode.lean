import ExactCVP.ReleaseBucketDraw
import ExactCVP.ReleaseParityRows
import ExactCVP.ReleaseFlexBucket
import ExactCVP.ReleaseDenseCoeffProgram

/-! # Fixed draw, parity and resident worker in one caller image -/

namespace CVPRelease.BucketJoint

open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)
open BucketDraw (Sample k len ep xp l r h j out)
open FlexBucket (request selected emitted pairedIDs stable overflow)
open Pilot


/-- No transfers, padding, or setup instructions between the three calls. -/
def suffix : Text := .seq ParityRows.parityText R.workText
def code : Text := .seq BucketDraw.code suffix
def program (pc : ℕ) : Program := fragment ctl (lowered code) pc

theorem suffix_size : (lowered suffix).size = 273 := rfl
theorem code_size : (lowered code).size = 323 := rfl

theorem program_length (pc : ℕ) : (program pc).length = 323 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, code_size]

variable {P : Program} {s : State} {u n b p Q pc e : ℕ} {xs : List (Coeff n)}

theorem split (place : At P pc (program pc)) :
    At P pc (BucketDraw.program pc) ∧
    At P (pc+50) (ParityRows.parityProgram (pc+50)) ∧
    At P (pc+65) (FlexBucket.program (pc+65)) := by
  change At P pc (fragment ctl (.seq (lowered BucketDraw.code)
    (.seq (lowered ParityRows.parityText) (lowered R.workText))) pc) at place
  exact ⟨place.first, place.second.first, place.second.second⟩

theorem room (place : At P pc (program pc)) : pc + 323 ≤ P.length := by
  have last : 322 < (program pc).length := by rw [program_length]; decide
  have atLast := place 322 last
  rw [List.getElem?_eq_getElem last] at atLast
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp atLast
  omega

/-- Exclusive end of the actual payload. The cell just before the payload is a gap. -/
def frontier (u n p e : ℕ) := out u n p + 2*e

theorem out_eq (u n p : ℕ) :
    out u n p = p + len u n + u*n + 4*u + 4*2^k u + 1 := by
  unfold out j h r l
  rw [BucketDraw.xp_eq]
  omega

theorem frontier_bound (pos : 0 < u) (le : e ≤ Q) :
    frontier u n p e ≤ p + len u n + u*n + 8*u + 1 + 2*Q := by
  have := (BucketDraw.bucket_range pos).1
  rw [frontier, out_eq]
  omega

theorem emitted_bound (φ : Sample xs.length n) :
    emitted Q φ xs ≤ min (xs.length*xs.length) Q := by
  rw [← FlexBucket.emitted_eq 258]
  exact (request 258 Q φ xs).emitted_le

/-- The two intermediate interfaces are instantiated at the actual addresses. -/
abbrev Ready (b p Q : ℕ) (xs : List (Coeff n)) (φ : Sample xs.length n) :=
  ParityRows.DrawEntry b p Q (l xs.length n p) (r xs.length n p)
    (h xs.length n p) (j xs.length n p) (out xs.length n p) φ xs

abbrev Prepared (b p Q : ℕ) (xs : List (Coeff n)) (φ : Sample xs.length n) :=
  ParityRows.Prepared b p Q (l xs.length n p) (r xs.length n p)
    (h xs.length n p) (j xs.length n p) (out xs.length n p) φ xs

variable {φ : Sample xs.length n} {v : State} {m z : Memory}

theorem handoff (lo : 258 ≤ b) (sep : b + xs.length*n ≤ p)
    (rows : Edge.TableAt s.mem b xs.get)
    (d : BucketDraw.Returned s xs.length n Q b p φ v) : Ready b p Q xs φ v.mem := by
  have tags := d.pilot xs []
  exact ⟨d.inputs.count, d.inputs.rank, d.inputs.rows,
    d.signed (by omega) (.inl sep) rows, d.desc, tags.1, tags.2⟩

theorem loaded (a : Prepared b p Q xs φ m z) : (request p Q φ xs).Loaded z :=
  ⟨a.resident.desc, a.resident.matrix, a.resident.offset, a.result.tagged⟩

#print axioms suffix
#print axioms code
#print axioms program
#print axioms split
#print axioms handoff
#print axioms loaded

end CVPRelease.BucketJoint
