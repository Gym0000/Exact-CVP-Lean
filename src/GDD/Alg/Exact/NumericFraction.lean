module

public import GDD.Alg.Exact.NumericTrace
import Mathlib.Tactic.Ring

@[expose] public section
namespace GDD.Alg.Exact.Numeric

def reciprocal (x : Eval Frac) : Eval Frac :=
  let n := x.out.num
  let d := x.out.den
  if hz : n = 0 then
    ⟨⟨0,1,by decide⟩,max x.bits 1,max x.slots 2,x.ops+3⟩
  else
    let result : Frac := ⟨if n < 0 then -(d : ℤ) else d,n.natAbs,Int.natAbs_pos.mpr hz⟩
    ⟨result,max x.bits (max 1 result.width),max x.slots 2,x.ops+(if n < 0 then 5 else 3)⟩

@[simp] theorem reciprocal_val (x) : (reciprocal x).out.val = x.out.val⁻¹ := by
  rw [reciprocal]
  dsimp only
  split
  · rename_i h; simp [Frac.val,h]
  · change (↑(if x.out.num < 0 then -(x.out.den : ℤ) else x.out.den) : ℚ) /
        ↑x.out.num.natAbs = (↑x.out.num / (x.out.den : ℚ))⁻¹
    rw [inv_div]
    split
    · rename_i h
      have he := Int.ofNat_natAbs_of_nonpos h.le
      have eq : (x.out.num.natAbs : ℚ) = -x.out.num := by
        rw [← Int.cast_natCast,he]; simp
      rw [eq]; simp
    · rename_i h
      have he := Int.natAbs_of_nonneg (le_of_not_gt h)
      have eq : (x.out.num.natAbs : ℚ) = x.out.num := by rw [← Int.cast_natCast,he]
      simp [eq]

theorem reciprocal_fits {x a} (h : FitsQ x a) : FitsQ (reciprocal x) (a+5) := by
  obtain ⟨⟨_,_,_⟩,hw⟩ := h
  obtain ⟨_,_⟩ := max_le_iff.mp hw
  rw [reciprocal]; dsimp only
  split
  · simp [FitsQ,Fits,Frac.width]; omega
  · split <;> simp [FitsQ,Fits,Frac.width, *] <;> omega

def isZero (x : Frac) : Eval Bool :=
  let f := decide (x.num = 0)
  ⟨f,max x.num.natAbs.size f.toNat.size,1,2⟩

@[simp] theorem zero_spec (x : Frac) : (isZero x).out = true ↔ x.val = 0 := by
  have hd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
  simp [isZero,Frac.val,hd]

theorem zero_fits (x : Frac) : Fits (isZero x) (x.width+2) := by
  have bit (f : Bool) : f.toNat.size ≤ 1 := by cases f <;> decide
  have := bit (decide (x.num = 0))
  simp only [Fits,isZero,Frac.width]; omega

def flip (x : Eval Bool) : Eval Bool :=
  ⟨!x.out,max x.bits (!x.out).toNat.size,max x.slots 1,x.ops+1⟩

theorem flip_fits {x a} (h : Fits x a) : Fits (flip x) (a+1) := by
  obtain ⟨_,_,_⟩ := h
  cases e : x.out <;> simp [Fits,flip,e] <;> omega

def both (a : Eval Bool) (b : Unit → Eval Bool) := branch a b (fun _ => flag false)
@[simp] theorem both_true (a b) : (both a b).out = true ↔ a.out = true ∧ (b ()).out = true := by
  cases h : a.out <;> simp [both,branch,flag,h]

theorem both_bound {a b A B} (ha : Fits a A) (hb : Fits (b ()) B) :
    Fits (both a b) (A+B+2) :=
  (branch_fits ha (fun _ => hb.mono (Nat.le_succ _)) (fun _ => (flag_fits false).mono (by omega))).mono
    (by omega)

end GDD.Alg.Exact.Numeric
