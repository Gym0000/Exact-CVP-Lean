import ExactCVP.ReleaseAuxEntrySpine

/-! # Constructing test inputs over arbitrary existing scratch

The test layout places the integer data first. The execution theorem
itself does not require this order, or even disjoint read-only sources.
-/

namespace CVPRelease.AuxEntry

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (Represents cache scale)
open Spec (Basis Coeff)
open PickScan (Fraction)
open ForestArgs (Args emitArgs)
open FlagImage (Local)
open Spine (Frame)
open RationalChart (projectOff)
open CVPBase (gsLengthSq)

namespace Boundary
open LinftySVP.Algorithm (init)
variable {m n : ℕ} {j : Job m n} {v : Memory}

private theorem put (v : Memory) (base : ℕ) (words : List ℤ) :
    ∃ u, WordsAt u base words ∧ SameOutside (rg base words.length) v u := by
  induction words generalizing base with
  | nil => exact ⟨v,wordsAt_nil _ _,SameOutside.refl _ _⟩
  | cons x xs ih =>
    obtain ⟨u,data,fr⟩ := ih (base+1)
    refine ⟨u.update base x,wordsAt_cons.mpr ⟨by simp,fun i => ?_⟩,fun i hi => ?_⟩
    · rw [Finsupp.update_apply,ite_eq_right (by omega : base+1+i.val ≠ base)]
      exact data i
    · rw [mem_rg,List.length_cons] at hi
      rw [Finsupp.update_apply,ite_eq_right (by omega : i ≠ base)]
      exact fr _ (by rw [mem_rg];omega)

def raw (j : Job m n) (v : Memory) : List ℤ :=
  [m,n,j.orig,j.D,j.free,v 165,v 166,j.child,j.xs.length,v 169,j.cur.start,j.raw.num,j.raw.den,
    j.cur.result.index,j.cur.cut,if j.cur.result.variance.isSome then 0 else 1,j.cur.cols,
    j.margin.num,j.margin.den,1]

def fields (j : Job m n) : Finset ℕ :=
  rg 160 20 ∪ rg j.orig ((n+1)*m) ∪ rg j.child (j.xs.length*j.cur.remaining)

/-- No code for construction of a cache, a projected target or a chart
appears in the fixture. The initial clock and peak are completely free. -/
theorem realize (ok : Valid j) (sep : j.orig+(n+1)*m ≤ j.child)
    (tail : Guest.Clean j.free v) (pc time peak : ℕ) :
    ∃ s, Input j s ∧ SameOutside (fields j) v s.mem ∧
      s.pc = pc ∧ s.time = time ∧ s.peak = peak := by
  obtain ⟨u,orig,one⟩ := put v j.orig (zm (Matrix.of j.X) ++ vw j.y)
  rw [ShearRAM.words_append,ShearRAM.matrix_length] at orig
  rw [List.length_append,ShearRAM.matrix_length,vw,List.length_ofFn,← Nat.succ_mul] at one
  have packed : GramRAM.Packed u j.orig j.X j.y := GramRAM.packed_iff.mpr
    ⟨Edge.tableAt_iff_words.mpr orig.1,Edge.rowAt_iff_words.mpr orig.2⟩
  obtain ⟨w,xs,two⟩ := put u j.child (j.xs.flatMap vw)
  rw [PickRow.flat_length] at two
  obtain ⟨y,reg,three⟩ := put w 160 (raw j v)
  change SameOutside (rg 160 20) w y at three
  let s : State := {init y with pc := pc, time := time, peak := peak}
  have frame : SameOutside (fields j) v y := by
    intro i hi
    simp only [fields,Finset.mem_union,not_or] at hi
    exact (three _ hi.1.1).trans ((two _ hi.2).trans (one _ hi.1.2))
  have high := ok.layout.high
  have child := ok.childHigh
  have old : GramRAM.Packed y j.orig j.X j.y := by
    intro i hi a
    have := Nat.mul_le_mul_right m hi
    rw [Nat.succ_mul] at sep
    exact ((two.union_trans three) _ (by simp only [Finset.mem_union,mem_rg];omega)).trans
      (packed i hi a)
  have rows : Edge.TableAt y j.child j.xs.get := by
    intro i a
    exact (three _ (by rw [mem_rg];omega)).trans
      (CenterRAM.coord_fields.mp ((PickRow.records_iff _ _).mp xs i) a)
  have clean : Guest.Clean j.free y := by
    intro i hi
    have := ok.childEnd
    exact (frame i (by simp only [fields,Finset.mem_union,mem_rg];omega)).trans (tail i hi)
  simp only [raw,wordsAt_cons,wordsAt_nil,and_true] at reg
  obtain ⟨dim,rank,base,den,free,_,_,ch,N,_,off,num,div,idx,cut,stop,cols,p,q,emit⟩ := reg
  have pair : SpineRise.targetPair y = j.margin := by rw [SpineRise.targetPair,p,q]
  exact ⟨s,⟨⟨dim,rank,base,den,free,ch,N,old,rows⟩,⟨off,num,div,idx,cut,stop,cols,pair,emit⟩,
    clean,rfl⟩,frame,rfl,rfl,rfl⟩

def host (before after : Program) := before ++ (program before.length ++ after)

theorem host_at (before after : Program) :
    At (host before after) before.length (program before.length) := by
  have h := (At.self (host before after)).right.left
  rw [Nat.zero_add] at h
  exact h

theorem fixture (ok : Valid j) (sep : j.orig+(n+1)*m ≤ j.child)
    (tail : Guest.Clean j.free v) (before after : Program) (time peak : ℕ) :
    ∃ s z k, SameOutside (fields j) v s.mem ∧ s.pc = before.length ∧
      s.time = time ∧ s.peak = peak ∧ Execution ok (host before after) s z k := by
  obtain ⟨s,input,fr,pc,clock,space⟩ := realize ok sep tail before.length time peak
  have site : At (host before after) s.pc (program s.pc) := pc.symm ▸ host_at before after
  obtain ⟨z,k,e⟩ := execute ok input site
  exact ⟨s,z,k,fr,pc,clock,space,e⟩

#print axioms realize
#print axioms host
#print axioms fixture

end Boundary
end CVPRelease.AuxEntry
