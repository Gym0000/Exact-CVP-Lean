import ExactCVP.ReleaseResultBits
import ExactCVP.ReleaseRefinement
import ExactCVP.ReleaseWalkFinishCost

/-!
# Reading the final coefficient vector at the public handoff

Every vector in the finite driver's support has bounded fields, including
failed solver paths. Thus a law-preserving refinement only has to return
an actual vector and the descriptors. The host-independent bound for
encoding, copying to address zero, and halting is derived here.
-/
namespace CVPRelease.ExitFields
open LinftySVP.Algorithm (Program State Memory addressBits)
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib.Compose (mem_rg)
open CVP.Parameters CVPRelease.Flow
open ResultBits (reply digits reply_rate digits_rate)
open LinkRate (scale_rate mul_zero_rate const_rate)
open Spec (Coeff Basis cvpBits)

variable {m n a p L F b : ℕ} {A : Basis m n} {t : Fin m → ℚ} {z : Coeff n}
  {c : CVP.Parameters.Schedule} {S Z body : Program} {U : Cost} {T : ℕ → ℕ} {s : State}

def win (L p : ℕ) : Window := ⟨258,p+1+reply L,digits L,by decide⟩

def overhead (L F pc : ℕ) :=
  let d := F + reply L + pc + 124
  (1 + 3*d + Nat.pow (digits L + d + 3) 2) * (22*reply L + 42)

theorem rate {f : Cost} (hf : HasRate f 0) (pc : ℕ) :
    HasRate (fun n L => overhead L (f n L) pc) 0 := by
  have d := ((hf.add reply_rate).add (const_rate pc)).add (const_rate 124)
  exact mul_zero_rate (((const_rate 1).add (scale_rate 3 d)).add
    (VoteRate.power_rate ((digits_rate.add d).add (const_rate 3)) 2))
    ((scale_rate 22 reply_rate).add (const_rate 42))

theorem cost {len : ℕ} (hp : p.size ≤ F) (hl : len ≤ reply L) (pc : ℕ) :
    PublicCopy.writebackBound (win L p) pc len ≤ overhead L F pc := by
  have top : addressBits (max (win L p).hi (pc+119)) ≤ F + reply L + pc + 124 := by
    change (max (p+1+reply L) (pc+119)).size ≤ _
    have a := WalkFinish.sum_size p 1
    have b := WalkFinish.sum_size (p+1) (reply L)
    have d := MixedRadix.bits_le (reply L)
    rw [ScalarBounds.bits_eq_size] at d
    have one : (1:ℕ).size = 1 := rfl
    have direct : (pc+119).size ≤ pc+119 := Nat.size_le.mpr Nat.lt_two_pow_self
    rcases le_total (p+1+reply L) (pc+119) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  change (1+3*addressBits (max (win L p).hi (pc+119))+
    (digits L+addressBits (max (win L p).hi (pc+119))+3)^2)*(22*len+42) ≤ _
  simp only [overhead,Nat.pow_eq]
  gcongr

/-- No bit, height, normalization or cost premises on the answer itself. -/
structure Row (L F : ℕ) (x : Exit (Coeff n)) : Prop where
  live : x.state.halted = false
  buffer : ∃ a p : ℕ, 257 < a ∧ a+n ≤ p ∧ reply L+1 ≤ p ∧ p.size ≤ F ∧
    x.state.mem 200 = 1 ∧ x.state.mem 202 = (a:ℤ) ∧ x.state.mem 203 = (n:ℤ) ∧
    x.state.mem 204 = (p:ℤ) ∧ ∀ i, x.state.mem (a+i.val) = x.value i

theorem ready (ind : LinearIndependent ℚ A.col) (t : Fin m → ℚ)
    {x : Exit (Coeff n)} (h : Row (cvpBits A t).length F x)
    (mem : x.value ∈ (Driver.law c S Z U T A t).support) :
    ∃ p, PublicCopy.Ready (win (cvpBits A t).length p) x.state.mem p (some x.value) ∧
      PublicCopy.writebackBound (win (cvpBits A t).length p) x.state.pc
        (Spec.answer x.value).length ≤ overhead (cvpBits A t).length F x.state.pc := by
  obtain ⟨fit,len⟩ := ResultBits.all ind t mem
  obtain ⟨a,p,hi,endA,endV,short,flag,src,count,ptr,arr⟩ := h.buffer
  refine ⟨p,⟨ptr,by omega,Nat.add_le_add_left len _,
    (Nat.succ_le_succ len).trans endV,.answer x.value a flag hi ?_ ?_ src count arr ?_⟩,
    cost short len _⟩
  · exact endA.trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right ..))
  · apply Finset.disjoint_left.mpr
    intro i hin hout
    rw [mem_rg] at hin hout
    omega
  · intro i
    exact (fit i).trans (by simp only [win,Window.env]; omega)

structure BodyRun (c : CVP.Parameters.Schedule) (body : Program) (s : State) (L b F : ℕ)
    (law : PMF (Coeff n)) (μ : PMF (Exit (Coeff n))) : Prop where
  run : Segment (Ports.image c body) s b μ
  marginal : μ.map Exit.value = law
  returns : ∀ x ∈ μ.support, Row L F x ∧ x.state.pc = 192+body.length ∧ x.state.time ≤ s.time+b

theorem refine_run (ind : LinearIndependent ℚ A.col) (t : Fin m → ℚ) {μ}
    (work : BodyRun c body s (cvpBits A t).length b F (Driver.law c S Z U T A t) μ) :
    ∃ ν, Ports.Refines c body s (b + overhead (cvpBits A t).length F (192+body.length))
      (Driver.law c S Z U T A t) ν := by
  refine ⟨_,(work.run.map some).weaken (Nat.le_add_right ..),?_,?_⟩
  · rw [← work.marginal, PMF.map_comp, PMF.map_comp]
    rfl
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    obtain ⟨out,pc,time⟩ := work.returns x hx
    have hit : x.value ∈ (Driver.law c S Z U T A t).support := by
      rw [← work.marginal]
      exact (PMF.mem_support_map_iff ..).mpr ⟨x,hx,rfl⟩
    obtain ⟨p,ok,fee⟩ := ready ind t out hit
    refine ⟨pc,out.live,_,p,ok,?_⟩
    rw [← pc]
    exact (Nat.add_le_add time fee).trans_eq (Nat.add_assoc ..)

#print axioms overhead
#print axioms ready
#print axioms refine_run
end CVPRelease.ExitFields
