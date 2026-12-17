import ExactCVP.ReleaseChoiceBounds
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseVoteRate

/-!
# Public coefficient and reply widths on the entire support

The same polynomial covers every input shape, every solver tape and
every returned candidate, with no hypothesis that preprocessing was
successful. No program needs the analysis clocks.
-/
namespace CVPRelease.ResultBits

open Spec (Basis Coeff cvpBits)
open CVPBase CVP.Parameters
open InputBounds (W basisWire)
open LinkRate (const_rate scale_rate mul_zero_rate length_rate)
open VoteRate (power_rate)
open MixedRadix (pushBits wireWidth)

variable {m n L : ℕ} {A : Basis m n} {t : Fin m → ℚ} {s : LLLState m n}
    {c : CVP.Parameters.Schedule} {S Z : FasterSVP.RAM.Program} {U : Cost} {T : ℕ → ℕ}

def base (L : ℕ) :=
  let D := W L
  let R := 72 * Nat.pow (L+L+D+1) 11 + D
  let P := 3+L+D+2*(1+L*(1+(1+L*D)))+1
  R + 2*P + 3

def digits (L : ℕ) := L + (W L + base L) + wireWidth L (W L)

def reply (L : ℕ) := L*(2*digits L+2)+1

theorem base_rate : HasRate (fun _ L => base L) 0 := by
  have L := length_rate
  have D := InputBounds.W_rate
  have R := (scale_rate 72 (power_rate (((L.add L).add D).add (const_rate 1)) 11)).add D
  have J := (const_rate 1).add (mul_zero_rate L D)
  have K := (const_rate 1).add (mul_zero_rate L ((const_rate 1).add J))
  have P := ((((const_rate 3).add L).add D).add (scale_rate 2 K)).add (const_rate 1)
  exact (R.add (scale_rate 2 P)).add (const_rate 3)

theorem digits_rate : HasRate (fun _ L => digits L) 0 := by
  have Z := InputBounds.W_rate
  have Y := length_rate
  have tiny := mul_zero_rate (scale_rate 128 (power_rate (Y.add (const_rate 1)) 3))
    (power_rate (Z.add (const_rate 1)) 3)
  exact (Y.add (Z.add base_rate)).add tiny

theorem reply_rate : HasRate (fun _ L => reply L) 0 :=
  (mul_zero_rate length_rate ((scale_rate 2 digits_rate).add (const_rate 2))).add (const_rate 1)

theorem walk_width (h : InputBounds.Bounds A t S U s L) :
    ChoiceBounds.width m n (W L) (basisWire L) + 2 ≤ base L := by
  have hm := h.original.rows
  have hn := h.original.cols
  have slots : RecursiveWidth.width m n (W L) ≤ 72*(L+L+W L+1)^11 := by
    refine (RecursiveWidth.width_le_polynomial ..).trans ?_
    rw [RecursiveWidth.polynomial,Nat.pow_eq]
    gcongr
  have moves := h.movement.fields
  have fuel : CorrectLength.fuel m n (W L) n ≤ 3+L+W L+2*(1+L*(1+(1+L*W L)))+1 := by
    have bits : n.size ≤ L := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hn
    unfold CorrectLength.fuel
    gcongr
  unfold base ChoiceBounds.width AllLists.outBits
  simp only [Nat.pow_eq]
  omega

theorem scalar_inputs (h : InputBounds.Bounds A t S U s L) :
    ChoiceBounds.Bounds s.basis t (W L) (basisWire L) :=
  ⟨h.output.represents.independent,h.state.basis,h.targets.direct.fields,
    fun w => ⟨(h.targets.warm w).1.fields,(h.targets.warm w).2.fields⟩,
    fun q mem => (h.grid.scale q mem).fits,h.movement.input⟩

theorem branch (h : InputBounds.Bounds A t S U s L) {z : Coeff n}
    (hz : z ∈ (Services.after RecPlan.fair (Services.oneSVP S U)
      (Services.oneZWT Z T) c t s).support) : NetBounds.Words z (digits L) := by
  have hm := h.original.rows
  have hn := h.original.cols
  by_cases ok : Regime.main c n = true
  · rw [Services.main_eq t s ok] at hz
    obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    have bound := ChoiceBounds.prepared (Regime.runs_iff.mp ok) (scalar_inputs h) Z S U T a ha
    have push := MixedRadix.push_bounds h.state.changeSize
      (show MixedRadix.Bounded a (base L) from fun i => (bound i).trans (walk_width h))
    intro i
    refine (push.output i).trans ?_
    have := (MixedRadix.bits_le n).trans hn
    unfold digits pushBits
    omega
  · rw [Services.after,ite_eq_right ok,← MixedRadix.evaluate_eq] at hz
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    have data := MixedRadix.bounds h.output.represents.independent
      (hm.trans (InputBounds.length_le_W L)) h.state.basis h.targets.direct.fields h.state.changeSize
    have small : wireWidth n (W L) ≤ wireWidth L (W L) := by
      unfold wireWidth
      simp only [Nat.pow_eq]
      gcongr
    unfold MixedRadix.evaluate
    dsimp only
    split
    · intro i
      refine (data.winnerWidth.2.2.output i).trans (le_trans ?_ (small.trans (Nat.le_add_left ..)))
      have := data.common
      simp only [MixedRadix.operandBits] at this
      omega
    · exact fun _ => Nat.zero_le _

theorem all (ind : LinearIndependent ℚ A.col) (t : Fin m → ℚ) {z : Coeff n}
    (hz : z ∈ (Driver.law c S Z U T A t).support) :
    NetBounds.Words z (digits (cvpBits A t).length) ∧
      (Spec.answer z).length ≤ reply (cvpBits A t).length := by
  obtain ⟨s,_,h,e⟩ := InputBounds.driver_support ind t hz
  have word := branch h e
  exact ⟨word,word.wire.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ h.original.cols) 1)⟩

#print axioms digits
#print axioms reply
#print axioms all
#print axioms reply_rate
end CVPRelease.ResultBits
