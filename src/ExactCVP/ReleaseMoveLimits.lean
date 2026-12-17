import ExactCVP.ReleaseCountGate
import ExactCVP.ReleaseMoveRestore

/-! # Original-input bounds for the saved words and the preallocated output -/
namespace CVPRelease.MoveLimits
open LinftySVP.Algorithm (State Memory Program bits)
open Spec (Basis cvpBits)
open CVP.Parameters (Cost Schedule HasRate hot)
open LinkRate (rank_rate length_rate const_rate mul_zero_rate scale_rate)
open FlagLayout (Bases)
open Greedy (Tapes replay)
open MoveCount (hBound uBound)
open Setup (size_self bits_nat)
open GramRebase (stageWidth stage_rate)
open InputBounds (W W_rate)
open CountGate (output)

variable {m n L w : ℕ} {A : Basis m n} {x : Tapes n} {t : Fin m → ℚ}
    {s z : State} {c : Schedule} {a : Bases}

def exponent (A : Basis m n) (x : Tapes n) := Moves.gridExponent (replay A x n).basis
def height (A : Basis m n) (x : Tapes n) := Moves.height (replay A x n).basis (exponent A x)
def count (A : Basis m n) (x : Tapes n) (c : Schedule) :=
  Moves.repetitions (height A x) (hot c n) 4

def upper (n L : ℕ) := hBound L n (W L)
def unitBits (n L : ℕ) := uBound L n (W L)
def digits (n L : ℕ) := 4*upper n L + 132*n + 51
def addr (n L : ℕ) := n + CanonGate.room n L + unitBits n L + upper n L + digits n L + 7
def width (c : Schedule) (n L : ℕ) :=
  addr n L + stageWidth L + L + c.q.size + c.h.size + (L*n+L)*stageWidth L + 1

theorem unit_rate : HasRate unitBits 0 := MainPrice.word W_rate
theorem upper_rate : HasRate upper 0 :=
  mul_zero_rate rank_rate ((W_rate.add unit_rate).add (const_rate 2))
theorem digits_rate : HasRate digits 0 :=
  ((scale_rate 4 upper_rate).add (scale_rate 132 rank_rate)).add (const_rate 51)
theorem addr_rate : HasRate addr 0 :=
  ((((rank_rate.add CanonGate.room_rate).add unit_rate).add upper_rate).add digits_rate).add
    (const_rate 7)
theorem width_rate (c : Schedule) : HasRate (width c) 0 :=
  (((((addr_rate.add stage_rate).add length_rate).add (const_rate c.q.size)).add
    (const_rate c.h.size)).add (mul_zero_rate
      ((mul_zero_rate length_rate rank_rate).add length_rate) stage_rate)).add (const_rate 1)

theorem bounds (full : LinearIndependent ℚ A.col) (t : Fin m → ℚ) (x : Tapes n) (c : Schedule) :
    let L := (cvpBits A t).length
    exponent A x ≤ unitBits n L ∧ height A x ≤ upper n L ∧
      (count A x c).size ≤ digits n L ∧ 0 < count A x c := by
  intro L
  have shape := InputBounds.input full t
  have wire := (shape.state x n).basisLength
  have le : m ≤ L := shape.rows
  have e : exponent A x ≤ unitBits n L := by
    refine (MoveCount.u_le _ wire).trans ?_
    simp only [unitBits,uBound,GridRAM.wordBound,GridRAM.count,GridRAM.last,Grid.steps,
      Grid.storedBits,Grid.matrixHeight,Grid.height,Grid.denomBits,L]
    gcongr
  have h : height A x ≤ upper n L := by
    unfold height
    rw [MoveCount.height_exact]
    exact Nat.mul_le_mul_left n (Nat.add_le_add_right (Nat.add_le_add wire e) _)
  have digit : (count A x c).size ≤ digits n L :=
    (MoveCount.count_size _ _).trans (Nat.add_le_add_right
      (Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ (MoveCount.hot_le c n))) _)
  refine ⟨e,h,digit,?_⟩
  unfold count Moves.repetitions Moves.blockSize
  simp only [Nat.pow_eq]
  positivity

theorem addr_le (full : LinearIndependent ℚ A.col) (r : CountGate.Ready c A t x a s z) :
    MoveReserve.width n (output A x a) (exponent A x) (height A x) (count A x c) ≤
      addr n (cvpBits A t).length := by
  obtain ⟨e,h,k,_⟩ := bounds full t x c
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (size_self _) ((size_self _).trans r.before.next)) ((size_self _).trans e))
      ((size_self _).trans h)) k) _

theorem header {D : ℤ} {v : Memory} (r : FlagLayout.Header c L m n D a n v)
    (hm : m ≤ L) (ha : a.free ≤ w) (hc : a.cols ≤ w) (hu : a.change ≤ w)
    (hs : SafeStart.a L ≤ w) (den : bits D ≤ stageWidth L)
    (j : ℕ) (lo : 240 ≤ j) (hi : j ≤ 255) :
    bits (v j) ≤ n + w + stageWidth L + L + c.q.size + c.h.size + 1 := by
  have b : SafeStart.initialWidth c n ≤ n := by
    unfold SafeStart.initialWidth CVP.Parameters.block; split
    · exact Nat.div_le_self ..
    · exact le_rfl
  have flag : (Regime.main c n).toNat ≤ 1 := Bool.toNat_le _
  interval_cases j <;>
    simp only [r.rank,r.rows,r.length,r.den,r.cols,r.change,r.next,r.index,r.left,r.main,
      r.source,r.divisor,r.saving,r.width,r.one,r.zero,bits_nat]
  all_goals first
    | exact den.trans (by omega)
    | exact (size_self _).trans (by omega)
    | exact (by omega)

#print axioms bounds
#print axioms addr_le
#print axioms header
end CVPRelease.MoveLimits
