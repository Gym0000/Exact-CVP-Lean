import ExactCVP.ReleaseRouteKeysRAMLoop

/-! # Exact instruction count for measuring the path width

The positive guard is the path value itself. It need not fit in an address.
The induction parameter is the number of remaining divisions.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm renaming Memory → Mem, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteKeysRAM

open Slots (Exact)

namespace Clock

open Setup
variable {W : Window} {s : Mem} {x a k : ℕ}

private theorem halve_exact (room : 256 < W.hi) (large : 2 ≤ (W.env 0).width)
    (hx : x.size ≤ (W.env 0).width) (ha : a.size ≤ (W.env 0).width)
    (vx : s 20 = (x : ℤ)) (va : s 21 = (a : ℤ)) :
    Exact W (block halveOps) s 4 loopWrites
      (fun u => u 20 = ((x / 2 : ℕ) : ℤ) ∧ u 21 = ((a + 1 : ℕ) : ℤ)) := by
  have one : mag 1 ≤ (W.env 0).width := show 1 ≤ _ by omega
  have two : mag 2 ≤ (W.env 0).width := large
  refine Exact.block halveOps ?_ ?_ ?_
  · simp [halveOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,vx,va,addrBits,FasterSVP.RAM.bitsN,one,two]
    omega
  · simp [halveOps,writesIn,Named.Op.lower,writeAddress,loopWrites]
  · simp [halveOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,vx,va]

private theorem measure (room : 256 < W.hi) (large : 2 ≤ (W.env 0).width)
    (len : x.size = k) (wide : k+a ≤ (W.env 0).width)
    (vx : s 20 = (x : ℤ)) (va : s 21 = (a : ℤ)) :
    Exact W (.whilePos r[20] (block halveOps)) s (k*7+3) loopWrites
      (fun v => v 21 = ((k+a : ℕ) : ℤ)) := by
  have ctrl : ctl ∈ loopWrites := by decide
  have test : mag (s 20) ≤ (W.env 0).width := by rw [vx,bits_nat,len]; omega
  induction k generalizing s x a with
  | zero =>
    have off : ¬0 < s 20 := by
      have : ¬0 < x := fun pos => by have := Nat.size_pos.mpr pos; omega
      omega
    exact ⟨_,Steps.whileDone off room test,by simp [Finsupp.update_apply,show ctl = 256 from rfl,va],
      (SameOutside.refl loopWrites s).update ctrl 1,prefixIn_whileDone off ctrl⟩
  | succ k ih =>
    have pos : 0 < x := Nat.size_pos.mp (by omega)
    have on : 0 < s 20 := by omega
    obtain ⟨v,step,⟨x',a'⟩,frame,pre⟩ :=
      halve_exact room large (by omega) ((size_self _).trans (by omega)) vx va
    have next : (x/2).size = k := by have := size_half pos; omega
    have dx : v.update ctl 1 20 = ((x/2 : ℕ) : ℤ) := by
      simp [Finsupp.update_apply,show ctl = 256 from rfl,x']
    have da : v.update ctl 1 21 = ((a+1 : ℕ) : ℤ) := by
      simp [Finsupp.update_apply,show ctl = 256 from rfl,a']
    obtain ⟨z,rest,val,fr,p⟩ := ih next (by omega) dx da (by rw [dx,bits_nat,next]; omega)
    rw [show (k+1)*7+3 = 1+4+2+(k*7+3) by omega,show k+1+a = k+(a+1) by omega]
    exact ⟨z,Steps.whileMore on room test step rest,val,(frame.update ctrl 1).trans fr,
      prefixIn_whileMore on ctrl step pre p⟩

theorem size_exact (room : 256 < W.hi) (large : 2 ≤ (W.env 0).width)
    (wide : x.size ≤ (W.env 0).width) (vx : s 20 = (x : ℤ)) :
    Exact W sizeText s (1+(x.size*7+3)) loopWrites (fun v => v 21 = (x.size : ℤ)) := by
  have zero : mag 0 ≤ (W.env 0).width := Nat.zero_le _
  have init : Exact W (.atom (.const r[21] 0)) s 1 loopWrites (fun v =>
      v 20 = (x : ℤ) ∧ v 21 = 0) := by
    apply atom
    · simp [Named.Op.lower]
    · simp [safeOp,Named.Op.lower,instruction,operands,memoryAddresses,zero]
      omega
    · simp [Named.Op.lower,writeAddress,loopWrites]
    · simp [Named.Op.lower,eval,Finsupp.update_apply,vx]
  refine init.seq Finset.Subset.rfl ?_
  rintro v _ ⟨arg,z⟩
  exact measure (a := 0) room large rfl wide arg z

end Clock

end CVPRelease.RouteKeysRAM
