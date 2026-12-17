module

public import LinftySVP.Layered.Impl.Kit
public import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticGCD
public import Mathlib.Data.Int.GCD

@[expose] public section


/-! The register loop used by extended gcd. Its two rows are the argument
order of Mathlib's xgcdAux, including its choices when an argument is zero. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Euclid
open Algorithm Structured Kit
open FasterSVP.GDD26.Lib.Binary (gcdIterations gcdIterations_step gcdIterations_le_size)

def updateRows : Ops := [
  .ediv 36 33 30, .emod 37 33 30,
  .mul 38 36 31, .sub 38 34 38, .mul 39 36 32, .sub 39 35 39,
  .add 33 30 40, .add 34 31 40, .add 35 32 40,
  .add 30 37 40, .add 31 38 40, .add 32 39 40]

def code : Text := .whilePos 30 (block updateRows)
def writes : Finset ℕ := insert ctl (Finset.Icc 30 39)

structure Rows (m : Memory) (r : ℕ) (s t : ℤ) (p : ℕ) (a b : ℤ) : Prop where
  divisor : m 30 = r
  left : m 31 = s
  right : m 32 = t
  dividend : m 33 = p
  oldLeft : m 34 = a
  oldRight : m 35 = b
  zero : m 40 = 0

/-- One column of the extended-Euclidean tableau. The cross-weight controls
the products and the two new coefficients even on the last iteration. -/
structure ColumnBound (r : ℕ) (s : ℤ) (p : ℕ) (a : ℤ) (K : ℕ) : Prop where
  current : s.natAbs ≤ K
  previous : a.natAbs ≤ K
  weight : p*s.natAbs + r*a.natAbs ≤ K

theorem product_bound {r s p a K} (h : ColumnBound r s p a K) :
    (((p/r : ℕ) : ℤ)*s).natAbs ≤ K := by
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact (Nat.mul_le_mul_right _ (Nat.div_le_self p r)).trans ((Nat.le_add_right ..).trans h.weight)

theorem advance {r s p a K} (h : ColumnBound r s p a K) (hr : 0 < r) :
    ColumnBound (p%r) (a-((p/r : ℕ) : ℤ)*s) r s K := by
  have triangle := Int.natAbs_sub_le a (((p/r : ℕ) : ℤ)*s)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at triangle
  have weight : r*(a-((p/r : ℕ) : ℤ)*s).natAbs + p%r*s.natAbs ≤ K := calc
    _ ≤ r*(a.natAbs+(p/r)*s.natAbs) + p%r*s.natAbs := by gcongr
    _ = (p%r+r*(p/r))*s.natAbs + r*a.natAbs := by ring
    _ ≤ K := by rw [Nat.mod_add_div]; exact h.weight
  exact ⟨(Nat.le_mul_of_pos_left _ hr).trans ((Nat.le_add_right ..).trans weight),h.current,weight⟩

theorem body {w : Window} {m : Memory} {r p K : ℕ} {s t a b : ℤ}
    (st : Rows m r s t p a b) (l : ColumnBound r s p a K) (h : ColumnBound r t p b K)
    (hr : 0 < r) (wr : r ≤ K) (wp : p ≤ K) (room : 256 < w.hi)
    (words : K.size ≤ (w.env 0).width) :
    let u := evalBlock updateRows m
    let q : ℤ := (p/r : ℕ)
    Steps w (block updateRows) m u 12 ∧ SameOutside writes m u ∧
      Rows (u.update ctl 1) (p%r) (a-q*s) (b-q*t) r s t := by
  have word {x : ℤ} (hx : x.natAbs ≤ K) : bits x ≤ (w.env 0).width :=
    (Nat.size_le_size hx).trans words
  have digit {x : ℕ} (hx : x ≤ K) : addressBits x ≤ (w.env 0).width :=
    (Nat.size_le_size hx).trans words
  have rwid := digit wr
  have pwid := digit wp
  have sw := word l.current
  have tw := word h.current
  have aw := word l.previous
  have bw := word h.previous
  have ps := word (product_bound l)
  have pt := word (product_bound h)
  have ns := word (advance l hr).current
  have nt := word (advance h hr).current
  have zeroWidth : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have qi : bits ((p : ℤ)/r) ≤ (w.env 0).width := digit ((Nat.div_le_self p r).trans wp)
  have ri : bits ((p : ℤ)%r) ≤ (w.env 0).width := digit ((Nat.mod_lt p hr).le.trans wr)
  simp only [Int.natCast_ediv] at ps pt ns nt
  obtain ⟨dr,ls,rt,dp,la,tb,zr⟩ := st
  have safe : safeBlock w updateRows m := by
    simp [updateRows,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,operands,
      memoryAddresses,Finsupp.update_apply,dr,ls,rt,dp,la,tb,zr]
    omega
  have touched : writesIn writes updateRows m := by
    simp [writesIn,updateRows,Op.writeAddress,Named.Op.lower,bank,writes,ctl]
  refine ⟨Steps.block _ safe,evalBlock_frame touched,?_⟩
  constructor <;> simp [evalBlock,updateRows,Named.Op.lower,bank,Op.eval,
    Finsupp.update_apply,show ctl = 256 from rfl,dr,ls,rt,dp,la,tb,zr]

/-- Each continuing iteration executes twelve arithmetic instructions and
three control instructions. The exit uses three further control instructions.
Every operand has at most K.size bits throughout the loop. -/
theorem run {w : Window} {K : ℕ} {m : Memory} {r p : ℕ} {s t a b : ℤ}
    (st : Rows m r s t p a b) (left : ColumnBound r s p a K) (right : ColumnBound r t p b K)
    (wr : r ≤ K) (wp : p ≤ K) (room : 256 < w.hi) (words : K.size ≤ (w.env 0).width) :
    ∃ u, Steps w code m u (15*gcdIterations p r+3) ∧ SameOutside writes m u ∧
      let result := Nat.xgcdAux r s t p a b
      u 33 = (result.1 : ℤ) ∧ u 34 = result.2.1 ∧ u 35 = result.2.2 ∧
      (u 34).natAbs ≤ K ∧ (u 35).natAbs ≤ K := by
  induction r using Nat.strong_induction_on generalizing m p s t a b with
  | ind r ih =>
    have guardWidth : bits (m 30) ≤ (w.env 0).width := st.divisor ▸ (Nat.size_le_size wr).trans words
    have control : ctl ∈ writes := Finset.mem_insert_self ..
    by_cases zero : r = 0
    · subst r
      have off : ¬0 < m 30 := by rw [st.divisor]; decide
      have doneRun := Steps.whileDone (r := (30 : Fin 256)) (body := block updateRows) off room guardWidth
      refine ⟨_,by simpa [code] using doneRun,(SameOutside.refl writes m).update control 1,?_⟩
      simp [show ctl = 256 from rfl,Finsupp.update_apply,st.dividend,st.oldLeft,st.oldRight,left.previous,right.previous]
    · have pos := Nat.pos_of_ne_zero zero
      have count := gcdIterations_step p r zero
      obtain ⟨step,same,rows⟩ := body st left right pos wr wp room words
      obtain ⟨u,rest,keep,answer⟩ := ih (p%r) (Nat.mod_lt p pos) rows (advance left pos)
        (advance right pos) ((Nat.mod_lt p pos).le.trans wr) wr
      have on : 0 < m 30 := by rw [st.divisor]; exact_mod_cast pos
      refine ⟨u,?_,(same.update control 1).trans keep,?_⟩
      · have follow := Steps.whileMore (r := (30 : Fin 256)) on room guardWidth step rest
        rw [show 15*gcdIterations p r+3 = 1+12+2+(15*gcdIterations r (p%r)+3) by rw [count]; omega]
        exact follow
      · simpa only [Nat.xgcdAux_rec pos,Int.natCast_ediv] using answer

end LinftySVP.Layered.Main.Impl.ReduceBasis.Euclid
