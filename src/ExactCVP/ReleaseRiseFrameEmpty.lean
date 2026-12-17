import ExactCVP.ReleaseRiseFrameLinked

/-! # An actual empty selector with adjacent tables at the lower frontier -/

namespace CVPRelease.RiseFrame

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_seq fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg)
open Spec (Coeff)
open FlagImage (Local Stage)

namespace Boundary
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Algorithm (run_add)
open FullTile.Boundary (start clean)
variable {F G R k w i j : ℕ} {m u v a b : Memory} {W : Window}
  {H : Program} {s t x y z : State} {xs : List (Coeff k)}
open TabAllocate.Minimum (c X A rep)

/-- The three geometry intervals are empty and start just after the spill. -/
def adjacent : TabAllocate.Bases := ⟨274,274,274,274⟩

def header (junk : ℤ) (k i : ℕ) : ℤ :=
  if i = 113 then 274 else if i = 117 then 0 else if i = 118 then 274 else
  if i = 140 then 0 else if i = 141 then k else if i = 142 then 274 else
  if i = 143 then 274 else if i = 144 then 4 else if i = 145 then 2 else
  if i = 146 then 3 else if i = 147 then 7 else if i = 164 then 265 else
  if i = 218 then 5 else junk

theorem selector_input (junk : ℤ) (k pc : ℕ)
    (call : Call 265 (start 265 pc (header junk k)).mem a) :
    TabAllocate.Input adjacent c (X k) TabAllocate.Minimum.y [] a := by
  have same (j : ℕ) (lo : 113 ≤ j) (hi : j ≤ 147) : a j = header junk k j := by
    rw [call.frame _ (by rw [mem_entry]; omega)]
    change (if j < 265 then header junk k j else 0) = _
    rw [ite_eq_left (by omega)]
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩ <;> rw [same _ (by decide) (by decide)] <;> rfl

/-- This worker is the entire released allocation and selection text.
It actually runs even with arbitrary stride and no rows. -/
theorem empty (before after : Program) (junk : ℤ) (k : ℕ) :
    let s := start 265 before.length (header junk k)
    let H := before ++ program TabAllocate.program before.length ++ after
    ∃ x y z j, Branch H TabAllocate.program 265 j s x y z ([] : List (Coeff k)) ∧
      TabAllocate.Execution H adjacent c (X k) TabAllocate.Minimum.y (A k) TabAllocate.Minimum.t
        (3/7) [] x y j ∧
      run H (31+j+31) s = PMF.pure z ∧ z.pc = before.length+523 ∧ z.halted = false ∧
      x.mem 159 = 265 ∧ x.mem 164 = 274 ∧ y.mem 218 = 274 ∧
      z.mem 164 = 274 ∧ z.mem 167 = 274 ∧ z.mem 168 = 0 ∧ z.mem 218 = 5 ∧
      readback k z.mem = [] ∧ Guest.Clean 274 z.mem ∧ z.mem 257 = junk ∧ z.mem 264 = junk := by
  intro s H
  have input : Input 265 s.mem := ⟨le_rfl,rfl,clean 265 before.length (header junk k)⟩
  have site : Guest.Placed H s.pc (program TabAllocate.program s.pc) := Dock.placed_between before _ after
  obtain ⟨first,worker,_⟩ := sites site
  obtain ⟨x,pre⟩ := enter_placed input rfl first
  rw [← pre.pc] at worker
  have inSel := selector_input junk k before.length pre.call
  have layout : TabAllocate.Below adjacent 0 k 0 := by constructor <;> simp [adjacent]
  obtain ⟨b,j,e,_,base,_,_,_,_,_,_,_⟩ := TabAllocate.empty_placed layout inSel (rep k) pre.live worker
  obtain ⟨kept,selected⟩ := allocated e (by decide : 265+9 ≤ adjacent.free) le_rfl pre.call.clean
  have ans : TabSelect.answer c (A k) TabAllocate.Minimum.t (3/7) [] = [] :=
    List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (TabSelect.answer_le ..))
  rw [ans] at selected
  have sel : Selected 265 274 274 ([] : List (Coeff k)) b.mem := by
    simpa only [TabAllocate.top,TabAllocate.output,TabAllocate.dense,adjacent,List.length_nil,
      Nat.zero_mul,Nat.add_zero] using selected
  have pc : b.pc = resumePC TabAllocate.program s.pc := by
    rw [resumePC,TabAllocate.program_length,e.returned.1,pre.pc]
  have mid : Inner 265 (resumePC TabAllocate.program s.pc) x.mem ([] : List (Coeff k)) b :=
    ⟨pc,e.returned.2.1,kept,274,274,sel⟩
  have seen : b ∈ (run H j x).support := by rw [e.returned.2.2,PMF.mem_support_pure_iff]
  obtain ⟨z,q⟩ := finish site pre seen mid
  have result := q.post.result.output sel
  have next := q.pc
  rw [program_length,TabAllocate.program_length] at next
  exact ⟨x,b,z,j,q,e,q.pure e.returned.2.2,next,q.post.live,pre.call.anchor,pre.call.free,
    base.trans inSel.ports.free,result.next.free,result.base,result.count,result.left,
    result.toChild.read,result.next.clean,result.saved.prior _ (by decide) (by decide),
    result.saved.prior _ (by decide) (by decide)⟩

#print axioms empty
end Boundary


end CVPRelease.RiseFrame
