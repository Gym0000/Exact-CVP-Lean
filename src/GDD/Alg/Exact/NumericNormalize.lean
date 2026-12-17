module

public import GDD.Alg.Exact.NumericFraction
import Mathlib.Data.Rat.Defs

/-! Metered reduction to the canonical rational representation. A pair of Euclidean
remainders shrinks the leading operand by at least one binary digit. -/
@[expose] public section
namespace GDD.Alg.Exact.Numeric

private theorem mod_pair {a r : ℕ} (hr : 0 < r) (lt : r < a) : 2*(a%r) < a := by
  by_cases h : 2*r ≤ a
  · have := Nat.mod_lt a hr; omega
  · rw [Nat.mod_eq_sub_mod lt.le,Nat.mod_eq_of_lt (by omega)]; omega

def euclid (a b : ℕ) : Eval ℕ :=
  let w := max 1 (max a.size b.size)
  if ha : a = 0 then ⟨b,w,2,1⟩ else
    let r := b%a
    if hr : r = 0 then ⟨a,max w r.size,2,3⟩ else
      let s := a%r
      let run := euclid s r
      ⟨run.out,max w (max r.size (max s.size run.bits)),max 2 run.slots,5+run.ops⟩
termination_by a
decreasing_by
  exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hr)).trans (Nat.mod_lt _ (Nat.pos_of_ne_zero ha))

theorem euclid_eq (a b : ℕ) : (euclid a b).out = a.gcd b := by
  rw [euclid]; dsimp only
  split
  · rename_i h; simp [h]
  · split
    · rename_i h; rw [Nat.gcd_rec a b,h,Nat.gcd_zero_left]
    · rename_i h
      rw [Nat.gcd_rec a b,Nat.gcd_rec (b%a) a]
      exact euclid_eq .. 
termination_by a
decreasing_by
  exact (Nat.mod_lt _ (Nat.pos_of_ne_zero (by assumption))).trans (Nat.mod_lt _ (Nat.pos_of_ne_zero (by assumption)))

theorem euclid_bounds (a b : ℕ) :
    (euclid a b).bits ≤ max 1 (max a.size b.size) ∧
    (euclid a b).slots ≤ 2 ∧ (euclid a b).ops ≤ 5*a.size+3 := by
  rw [euclid]
  dsimp only
  split
  · simp_all
  · rename_i ha
    have rlt := Nat.mod_lt b (Nat.pos_of_ne_zero ha)
    have rsize := Nat.size_le_size rlt.le
    split
    · simp_all
    · rename_i hr
      have bound := mod_pair (Nat.pos_of_ne_zero hr) rlt
      have small : (a%(b%a)).size < a.size := by
        have big := Nat.lt_size_self a
        cases e : a.size with
        | zero => exact False.elim (ha (Nat.size_eq_zero.mp e))
        | succ k => apply Nat.lt_succ_of_le; apply Nat.size_le.mpr; rw [e,pow_succ] at big; omega
      obtain ⟨_,_,_⟩ := euclid_bounds (a%(b%a)) (b%a)
      dsimp only
      omega
termination_by a
decreasing_by
  exact (Nat.mod_lt _ (Nat.pos_of_ne_zero (by assumption))).trans (Nat.mod_lt _ (Nat.pos_of_ne_zero (by assumption)))

def canonical (x : Eval Frac) : Eval ℚ :=
  let n := x.out.num
  let d := x.out.den
  let g := euclid n.natAbs d
  let q : ℚ := ⟨n/g.out, d/g.out, Rat.normalize.den_nz x.out.pos.ne' (euclid_eq ..),
    Rat.normalize.reduced x.out.pos.ne' (euclid_eq ..)⟩
  ⟨q,max x.bits (max g.bits (max q.num.natAbs.size q.den.size)),
    max x.slots (2+g.slots),x.ops+1+g.ops+2⟩

theorem canonical_eq (x : Eval Frac) : (canonical x).out = x.out.val := by
  have same : (canonical x).out = Rat.normalize x.out.num x.out.den x.out.pos.ne' := by
    apply Rat.ext <;> simp [canonical,euclid_eq]
  rw [same,Rat.normalize_eq_mkRat,Rat.mkRat_eq_divInt,Rat.divInt_eq_div,Int.cast_natCast]
  rfl

theorem canonical_bound {x w} (h : FitsQ x w) : Fits (canonical x) (6*w+8) ∧
    (canonical x).out.num.natAbs.size ≤ w ∧ (canonical x).out.den.size ≤ w := by
  have ⟨hg₁,hg₂,hg₃⟩ := euclid_bounds x.out.num.natAbs x.out.den
  have gd := Rat.normalize.dvd_num (euclid_eq x.out.num.natAbs x.out.den)
  have hn := Nat.size_le_size (Nat.div_le_self x.out.num.natAbs (euclid x.out.num.natAbs x.out.den).out)
  have hd := Nat.size_le_size (Nat.div_le_self x.out.den (euclid x.out.num.natAbs x.out.den).out)
  obtain ⟨⟨_,_,_⟩,hw⟩ := h
  simp only [Fits,canonical,Frac.width,Int.natAbs_ediv_of_dvd gd,Int.natAbs_natCast] at *
  omega

end GDD.Alg.Exact.Numeric
