import ExactCVP.ReleaseFlexBucketBoundary

/-! # A matrix-first test with a high base, negative entries and repeated rows -/

namespace CVPRelease.FlexBucket.Test

open CVP.Recombination (Draw)
open Spec (Coeff)
open LinftySVP.Algorithm (Memory State Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Pilot

def base : ℕ := 2^120
def draw : Draw 2 2 := (!![1,1;0,1], ![0,1])
def rows : List (Coeff 2) := [![-1,0], ![0,1], ![-1,0], ![2,-3], ![1,1], ![0,-2]]

/-- Left keys are 2,3,2,3,1,0. The affine shift swaps the two low-bit
choices. Positions 0 and 2 carry identical signed rows. -/
def expected : List (ℕ × ℕ) :=
  [(5,4), (4,5), (0,1), (0,3), (2,1), (2,3), (1,0), (1,2), (3,0), (3,2)]

/-- Check all descriptor values and the tagged input bits, including parity
of negative coefficients. Register 206 points past the matrix. -/
theorem layout {p Q : ℕ} {s : Memory} :
    (request p Q draw rows).Loaded s ↔
      B.desc s 6 2 2 Q (p+4) p (p+6) (p+18) (p+24)
        (p+30) (p+44) (p+59) ∧
      B.Tagged s p [true,true,false,true] ∧
      B.Tagged s (p+4) [false,true] ∧
      B.Tagged s (p+6)
        [true,false, false,true, true,false, false,true, true,true, false,false] := Iff.rfl

theorem count : (TileRows.hashPairs draw rows).length = 10 := by decide

theorem order : (stable draw rows).map R.Check.positions = expected := by decide

theorem quota_test :
    (request base 9 draw rows).K = 10 ∧ (request base 9 draw rows).result = [] ∧
    (request base 10 draw rows).result.map R.Check.positions = expected ∧
    (request base (2^180) draw rows).result.map R.Check.positions = expected := by
  rw [K_eq_length, result_eq, result_eq, result_eq]
  simp only [selected, count]
  decide

/-- A nonempty two-row input with no matches accepts a zero quota. -/
theorem zero_success {s : Memory}
    (loaded : (request base 0 ((!![1], ![1]) : Draw 1 1) [![-1], ![1]]).Loaded s) :
    let I := request base 0 ((!![1], ![1]) : Draw 1 1) [![-1], ![1]]
    Runs I.win R.workText s (R.coreSteps 2 1 1 0) I.Writes
      (fun z => R.Check.readWords z = (true,0,[]) ∧ overflow z = false) := by
  apply (resident (by decide) (by decide) (by decide) loaded).result
  intro z _ res
  rw [res.words, res.exceeded]
  decide

/-- The actual emitted words at the relocated output agree with the ID list
above, both at the cutoff and for arbitrarily large quotas. -/
theorem signed {p Q : ℕ} (hp : 258 ≤ p) (ok : 10 ≤ Q) {t : State} {P : Program}
    (loaded : (request p Q draw rows).Loaded t.mem) (live : t.halted = false)
    (code : At P t.pc (program t.pc)) :
    ∃ b v, Paid p Q draw rows P t v b ∧
      R.Check.readWords v.mem = (true,10,expected) ∧
      R.Check.readPairs v.mem (p+59) 10 = expected ∧
      R.Check.readPayload rows.get v.mem = TileRows.hashPairs draw rows ∧
      v.mem (p+58) = t.mem (p+58) ∧ v.mem (p+79) = t.mem (p+79) := by
  obtain ⟨b,v,ret⟩ := paid (by decide) (by decide) hp loaded live code
  have fit := count.trans_le ok
  obtain ⟨_,_,words,_,values⟩ := ret.result.accept fit
  rw [count,order] at words
  have ids := ret.result.raw_ids
  rw [selected, emitted, ite_eq_left fit, ite_eq_left fit, count, order] at ids
  refine ⟨b,v,ret,words,ids,values,?_,?_⟩
  · exact ret.final.high _ (by omega) (.inr (.inl rfl))
  · apply ret.final.high _ (by omega)
    rw [emitted, ite_eq_left fit, count]
    exact .inr (.inr le_rfl)

/-- A base much larger than the data and a quota larger than the base. -/
theorem large_words {t : State} {P : Program}
    (loaded : (request base (2^180) draw rows).Loaded t.mem) (live : t.halted = false)
    (code : At P t.pc (program t.pc)) :
    ∃ b v, Paid base (2^180) draw rows P t v b ∧
      R.Check.readWords v.mem = (true,10,expected) ∧
      R.Check.readPairs v.mem (base+59) 10 = expected ∧
      R.Check.readPayload rows.get v.mem = TileRows.hashPairs draw rows ∧
      v.mem (base+58) = t.mem (base+58) ∧ v.mem (base+79) = t.mem (base+79) :=
  signed (by decide) (by decide) loaded live code

#print axioms layout
#print axioms quota_test
#print axioms zero_success
#print axioms signed
#print axioms large_words

end CVPRelease.FlexBucket.Test
