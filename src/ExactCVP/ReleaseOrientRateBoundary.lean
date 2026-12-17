import ExactCVP.ReleaseOrientRateTrace
import ExactCVP.ReleaseOrientRateWarm

/-! # Boundary checks on the full relocated program -/
namespace CVPRelease.OrientRate.Boundary

open CVP.Parameters (Schedule Fits)
open LinftySVP.Algorithm (Program State run)
open OrientFork (Request read)
open OrientFork.Test (load start regs xs ys)
open OrientSwitch.Test (sample entry input dirty clean_loaded tie_output)
open OrientLink (program price limit slot width data)
open CVPRelease.Flow (Exit)
open Spec (Coeff)

variable {m n K : ℕ} {r : Request m n} {P Z : Program} {s z : State}
  {T : ℕ → ℕ} {μ : PMF (Exit (Coeff n))} {c : Schedule} {ρ δ : ℝ}

/-- Exercise the linked slot between an unused prefix and a continuation. -/
def host (Z : Program) := OrientSwitch.Test.host (slot Z)

theorem site (Z : Program) : Guest.Placed (host Z) 1 (program 1 Z) :=
  OrientSwitch.Test.here (slot Z)

theorem relocate (Z : Program) :
    (host Z).length = 7049 + 32*Z.length ∧
    OrientSwitch.exitPC (slot Z) 1 = 7048 + 32*Z.length := by
  change (([.halt] : Program) ++ program 1 Z ++ ([.halt] : Program)).length = _ ∧ _
  rw [List.length_append,List.length_append,OrientLink.length,exit_eq,List.length_singleton]
  omega

theorem at_cutoff (Z : Program) (K : ℕ) :
    let a := entry 3 xs ys
    let d := sample 3 xs ys
    d.count = d.cutoff ∧
    ∃ y, run (host Z) 228 a = PMF.pure y ∧
      y.pc = 7048+32*Z.length ∧ y.mem 217 = 273 ∧ y.mem 225 = 274 ∧ y.mem 273 = -5 ∧
      228 ≤ price d (host Z) Z K 1 ∧ y.time ≤ a.time + price d (host Z) Z K 1 := by
  intro a d
  obtain ⟨raw,_,clean⟩ := input (by decide : 0 < 3) (.inl rfl) (.inl rfl)
  have tail : Guest.Clean d.stop a.mem :=
    fun i hi => clean i (by change 274 ≤ i at hi; omega)
  have small : d.Small := by decide
  obtain ⟨_,y,_,ret,_⟩ := OrientSwitch.sparse_call (s:=a) (body:=slot Z) raw small tail rfl (site Z)
  have le : d.sparseCost d.inputBits (OrientSwitch.exitPC (slot Z) 1) ≤
      price d (host Z) Z K 1 := by
    rw [price,OrientSwitch.charge,ite_eq_left small]
    exact (d.sparse_cap small _ _).trans (Nat.mul_le_mul_left _ (OrientFork.uniform_poly le_rfl))
  obtain ⟨_,_,_,_,_,_,ptr,top,ans⟩ := tie_output ret.result
  exact ⟨by decide,y,ret.paid.span.run,ret.next.trans (relocate Z).2,ptr,top,ans,
    (ret.paid.ticks (d.sparse_charge _ _)).trans le,ret.charged.time.trans
      (Nat.add_le_add_left le _)⟩

theorem one_over (Z : Program) (K : ℕ) :
    let a := entry 1 xs ys
    let d := sample 1 xs ys
    d.count = d.cutoff+1 ∧
    ∃ v, run (host Z) 22 a = PMF.pure v ∧ v.pc = 30 ∧ v.mem 210 = 0 ∧
      Guest.Placed (host Z) v.pc (OrderPair.program v.pc Z) ∧
      OrderPair.price (data d) (host Z) Z K (width d) v ≤ price d (host Z) Z K 1 := by
  intro a d
  obtain ⟨raw,high,clean⟩ := input (by decide : 0 < 1) (.inl rfl) (.inl rfl)
  have big : d.cutoff < d.count := by decide
  obtain ⟨v,path,out⟩ := OrientSwitch.dense_handoff (s:=a) (body:=slot Z) raw high clean rfl
    (site Z) big
  refine ⟨by decide,v,path.paid.span.run,out.site,out.flag,out.placed,?_⟩
  apply (OrientLink.billed (OrientLink.from_test out) (host Z) Z K).trans
  have large : ¬d.Small := not_le.mpr big
  rw [out.site,price,OrientSwitch.charge,ite_eq_right large]
  exact (Nat.le_add_right ..).trans (Nat.le_add_left ..)

/-- Both lists use zero-width rows at the same address. -/
noncomputable def flat (c : Schedule) (F x y : ℕ) : Request 0 0 :=
  ⟨c,0,0,fun _ => false,List.replicate x 0,List.replicate y 0,F,F,F,F,F,F⟩

theorem flat_width (c : Schedule) (F x y : ℕ) : (flat c F x y).inputBits = 0 :=
  Nat.eq_zero_of_le_zero (max_le
    (listBits_le (fun _ _ i => Fin.elim0 i)) (listBits_le (fun _ _ i => Fin.elim0 i)))

theorem flat_entry (c : Schedule) (pos : 0 < c.q) (x y F : ℕ) (hi : 265 ≤ F) (Z : Program) :
    let d := flat c F x y
    Entry d (host Z) Z (start (load d dirty)) := by
  intro d
  have lay : OrientFork.Layout d := by
    constructor <;> constructor <;> simp only [d,flat,Nat.mul_zero,Nat.add_zero] <;> omega
  exact ⟨⟨pos,lay,regs ..,fun _ i => Fin.elim0 i,fun _ i => Fin.elim0 i,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,⟨hi,hi,hi,hi,hi⟩,
    fun i h => clean_loaded d i (hi.trans h),rfl,site Z⟩

/-- Either list can be empty, and F may be arbitrarily large. No bounds
on the unexecuted solver are used. -/
theorem empty (pos : 0 < c.q) (x y F : ℕ) (hi : 265 ≤ F) (zero : x = 0 ∨ y = 0) (Z : Program) :
    let d := flat c F x y
    let a := start (load d dirty)
    ∃ v, run (host Z) 63 a = PMF.pure v ∧ v.pc = 7048+32*Z.length ∧
      v.mem 217 = (F:ℤ) ∧ v.mem 225 = (F:ℤ) ∧ Guest.Clean F v.mem := by
  intro d a
  have init := flat_entry c pos x y F hi Z
  have miss : d.u = 0 ∨ d.v = 0 := by
    simpa only [d,flat,Request.u,Request.v,List.length_replicate] using zero
  obtain ⟨v,runAt,out,ptr,top,_,tail,_⟩ :=
    OrientSwitch.empty_call (s:=a) (body:=slot Z) init.raw miss init.clean rfl (site Z)
  rw [Nat.zero_sub] at runAt
  exact ⟨v,runAt,out.pc.trans (relocate Z).2,ptr,top,tail⟩

#print axioms host
#print axioms site
#print axioms relocate
#print axioms at_cutoff
#print axioms one_over
#print axioms flat_width
#print axioms flat_entry
#print axioms empty
end CVPRelease.OrientRate.Boundary
