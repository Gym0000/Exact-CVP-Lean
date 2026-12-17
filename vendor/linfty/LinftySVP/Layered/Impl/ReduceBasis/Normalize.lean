module

public import LinftySVP.Layered.Impl.ReduceBasis.Bezout
public import LinftySVP.Layered.Impl.ReduceBasis.Traversal
public import LinftySVP.Implementation.FractionNormalize

@[expose] public section


/-! Normalize any signed numerator/denominator pair to the canonical
rational words used by C5. Division by zero yields the canonical 0/1. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Normalize
open Algorithm Structured Kit

def denominSign : Ops := [.const 22 0, .sub 23 22 21]
def flip : Ops := [.sub 20 22 20, .sub 21 22 21]
def zero : Ops := [.const 20 0, .const 21 1]
def signCode : Text := .ifPos 21 .skip
  (.seq (block denominSign) (.ifPos 23 (block flip) (block zero)))
def divide : Ops := [.ediv 10 20 33, .ediv 11 21 33]
def code : Text := .seq signCode (.seq Bezout.code (block divide))
def writes : Finset ℕ := {10,11} ∪ (Finset.Icc 20 23 ∪ Bezout.writes)

def signWrites : Finset ℕ := insert ctl (Finset.Icc 20 23)

theorem orient {w : Window} {m : Memory} (p q : ℤ) (pp : m 20=p) (qq : m 21=q)
    (B : ℕ) (hp : bits p ≤ B) (hq : bits q ≤ B) (one : 1≤B)
    (room : 256 < w.hi) (wide : B ≤ (w.env 0).width) :
    ∃ t k, Steps w signCode m t k ∧ k ≤ 10 ∧ SameOutside signWrites m t ∧
      0 < t 21 ∧ bits (t 20) ≤ B ∧ bits (t 21) ≤ B ∧ (t 20 : ℚ)/(t 21 : ℚ)=(p : ℚ)/q := by
  have qWidth : bits (m 21) ≤ (w.env 0).width := qq ▸ hq.trans wide
  have control : ctl ∈ signWrites := Finset.mem_insert_self ..
  by_cases pos : 0 < q
  · have on : 0 < m 21 := qq ▸ pos
    exact ⟨m,_,Steps.ifTrue on room qWidth (Steps.skip w m),by decide,SameOutside.refl signWrites m,
      qq ▸ pos,pp ▸ hp,qq ▸ hq,by rw [pp,qq]⟩
  have zs : bits (0:ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have os : bits (1:ℤ) ≤ (w.env 0).width := one.trans wide
  have safe : safeBlock w denominSign m := by
    simp [denominSign,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,operands,
      memoryAddresses,Finsupp.update_apply,qq]; omega
  have owned : writesIn signWrites denominSign m := by
    simp [signWrites,denominSign,writesIn,Op.writeAddress,Named.Op.lower,bank]
  let a := evalBlock denominSign m
  have data : a 20=p ∧ a 21=q ∧ a 22=0 ∧ a 23= -q := by
    simp [a,denominSign,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,pp,qq]
  obtain ⟨ap,aq,az,negq⟩ := data
  have negw : bits (a 23) ≤ (w.env 0).width := by
    simpa [negq,bits,FasterSVP.RAM.bits] using hq.trans wide
  have off : ¬0 < m 21 := qq ▸ pos
  by_cases neg : q < 0
  · have yes : 0 < a 23 := by omega
    have ok : safeBlock w flip a := by
      simp [flip,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,operands,
        memoryAddresses,Finsupp.update_apply,ap,aq,az]; omega
    have fw : writesIn signWrites flip a := by simp [signWrites,flip,writesIn,Op.writeAddress,Named.Op.lower,bank]
    have nested := (Steps.block _ safe).seq (Steps.ifTrue (r := (23 : Fin 256)) (b := block zero) yes room negw (Steps.block _ ok))
    have all := Steps.ifFalse (r := (21 : Fin 256)) (a := .skip) off room qWidth nested
    refine ⟨_,_,all,by decide,((evalBlock_frame owned).trans (evalBlock_frame fw)).update control 1,?_⟩
    let t := (evalBlock flip a).update ctl 1
    have read : t 20 = -p ∧ t 21 = -q := by
      simp [t,flip,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl,ap,aq,az]
    change 0 < t 21 ∧ bits (t 20) ≤ B ∧ bits (t 21) ≤ B ∧ (t 20 : ℚ)/(t 21 : ℚ) = _
    rw [read.1,read.2]
    exact ⟨by omega,by simpa [bits,FasterSVP.RAM.bits] using hp,
      by simpa [bits,FasterSVP.RAM.bits] using hq,by simp⟩
  · have eq : q=0 := by omega
    have no : ¬0 < a 23 := by omega
    have ok : safeBlock w zero a := by
      simp [zero,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses]; omega
    have fw : writesIn signWrites zero a := by simp [signWrites,zero,writesIn,Op.writeAddress,Named.Op.lower,bank]
    have nested := (Steps.block _ safe).seq (Steps.ifFalse (r := (23 : Fin 256)) (a := block flip) no room negw (Steps.block _ ok))
    have all := Steps.ifFalse (r := (21 : Fin 256)) (a := .skip) off room qWidth nested
    refine ⟨_,_,all,by decide,(((evalBlock_frame owned).trans (evalBlock_frame fw)).update control 1).update control 1,?_⟩
    simp [zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl,
      eq,show bits 0=0 from rfl,show bits 1=1 from rfl,one]

/-- Registers 20/21 contain the raw pair. Result 10/11 is canonical, with
a positive denominator. The input pair may be overwritten on a sign change. -/
theorem run {w : Window} {m : Memory} (p q : ℤ) (pp : m 20=p) (qq : m 21=q)
    (B : ℕ) (hp : bits p ≤ B) (hq : bits q ≤ B) (one : 1≤B)
    (room : 256 < w.hi) (wide : B ≤ (w.env 0).width) :
    let r : ℚ := (p : ℚ)/q
    ∃ t k, Steps w code m t k ∧ k ≤ 34+30*B ∧ SameOutside writes m t ∧
      t 10=r.num ∧ t 11=(r.den : ℤ) ∧ bits (t 10) ≤ B ∧ bits (t 11) ≤ B := by
  obtain ⟨s,i,orientRun,ic,os,pos,wp,wq,value⟩ := orient p q pp qq B hp hq one room wide
  let x := s 20
  let y := s 21
  let K := max x.natAbs y.natAbs
  change x.natAbs.size ≤ B at wp
  change y.natAbs.size ≤ B at wq
  have small : K.size ≤ B := by
    rcases le_total x.natAbs y.natAbs with le|le
    · simpa only [K,max_eq_right le] using wq
    · simpa only [K,max_eq_left le] using wp
  obtain ⟨u,j,bez,jc,bs,g,_,_,_,_⟩ := Bezout.run x y K rfl rfl (le_max_left ..) (le_max_right ..)
    ((Int.natAbs_pos.mpr (ne_of_gt pos)).trans_le (le_max_right ..)) room (small.trans wide)
  have ux : u 20=x := bs 20 (by decide)
  have uy : u 21=y := bs 21 (by decide)
  have wg : bits (u 33) ≤ B := by
    rw [g]
    exact (Nat.size_le_size (Nat.gcd_le_right x.natAbs (Int.natAbs_pos.mpr (ne_of_gt pos)))).trans wq
  have safe : safeBlock w divide u := by
    simp [divide,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
      operands,Finsupp.update_apply,ux,uy]; change bits x ≤ B at wp; change bits y ≤ B at wq; omega
  have touched : writesIn {10,11} divide u := by simp [divide,writesIn,Op.writeAddress,Named.Op.lower,bank]
  have mix := orientRun.seq (bez.seq (Steps.block _ safe))
  have frame : SameOutside writes m (evalBlock divide u) := (os.mono (show signWrites ⊆ writes by decide)).trans
    ((bs.mono (show Bezout.writes ⊆ writes by decide)).trans ((evalBlock_frame touched).mono Finset.subset_union_left))
  have canonical := Implementation.FractionNormalize.canonical_fields x y pos
  have widths := Implementation.FractionNormalize.canonical_width x y pos B wp wq
  change (x : ℚ)/y = _ at value
  rw [value] at canonical widths
  have out : (evalBlock divide u) 10=x/(Int.gcd x y : ℤ) ∧ (evalBlock divide u) 11=y/(Int.gcd x y : ℤ) := by
    simp [divide,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ux,uy,g]
  have h₁ := out.1.trans canonical.1.symm
  have h₂ := out.2.trans canonical.2.symm
  have xb : x.natAbs.size ≤ B := wp
  exact ⟨_,_,mix,by change i+(j+2) ≤ _; omega,frame,h₁,h₂,h₁ ▸ widths.1,h₂ ▸ widths.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.Normalize
