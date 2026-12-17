import ExactCVP.ReleaseMoveLaunch
import ExactCVP.ReleaseMovePrice

/-!
# Paying for the concrete dynamic movement loop, including its control words

The price of an issued guest need not be monotone in its query length.
The finite maximum in the stream proof ranges over physical addresses
of the given width. It is bounded here without charging that maximum as
a computation or supplying it as a word to the host.
-/
namespace CVPRelease.StreamCharge
open LinftySVP.Algorithm (Program State addressBits)
open CVP.Parameters (Schedule Cost HasRate gamma alpha Fits)
open LinkRate (const_rate mul_zero_rate scale_rate)
open MoveLimits (addr width digits count height exponent addr_rate digits_rate width_rate)
open MoveStream (testPC resetPC)
open MovePrice (countBudget grownBits)
open Spec (Basis cvpBits)
open Greedy (Tapes replay)
open GramRebase (current matrix)
open CountGate (output)
open FlagLayout (Bases)

variable {P pc l F m n : ℕ} {c : Schedule} {U f : Cost} {S : Program} {ρ δ : ℝ}
    {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n} {a : Bases} {s : State}

def cap (c : Schedule) : Cost := fun n L => grownBits c addr n L + digits n L

def block (F pc l : ℕ) := (1+3*(F+pc)+(0+(F+pc)+3)^2)*l

def control (S : Program) (pc F : ℕ) :=
  block F (testPC pc S) 6 + (1+addressBits 22+addressBits pc+F)

def bank (c : Schedule) : Cost := fun n L =>
  Spill.costBound MoveReserve.slots (width c n L) (addr n L)

noncomputable def per (c : Schedule) (S : Program) (U : Cost) (pc : ℕ) : Cost := fun n L =>
  MovePrice.budget S U (cap c) pc (resetPC pc S) n L + control S pc (cap c n L)

noncomputable def budget (c : Schedule) (S : Program) (U : Cost) (pc : ℕ) : Cost := fun n L =>
  bank c n L + (block (cap c n L) (pc+84+3) 3 + countBudget c n L * per c S U (pc+84+3) n L +
    bank c n L)

theorem cap_rate (fit : Fits c ρ δ) : HasRate (cap c) 0 :=
  (MovePrice.grownBits_rate fit addr_rate).add digits_rate

theorem block_rate (hf : HasRate f 0) (pc l : ℕ) :
    HasRate (fun n L => block (f n L) pc l) 0 := by
  have a := hf.add (const_rate pc)
  have q := ((const_rate 0).add a).add (const_rate 3)
  exact mul_zero_rate (((const_rate 1).add (scale_rate 3 a)).add (SvcRate.pow_rate q 2)) (const_rate l)

theorem bank_rate (c : Schedule) : HasRate (bank c) 0 := by
  have q := ((width_rate c).add addr_rate).add (const_rate 3)
  exact mul_zero_rate (((const_rate 1).add (scale_rate 3 addr_rate)).add (SvcRate.pow_rate q 2))
    (const_rate (3*MoveReserve.slots))

theorem rate (fit : Fits c ρ δ) (hu : HasRate U ρ) (S : Program) (pc : ℕ) :
    HasRate (budget c S U pc) (1-alpha c) := by
  let j := pc+84+3
  have hc := cap_rate fit
  have r : HasRate (fun n L => control S j (cap c n L)) 0 :=
    (block_rate hc (testPC j S) 6).add (((const_rate (1+addressBits 22+addressBits j))).add hc)
  have step : HasRate (per c S U j) (max 0 ρ) :=
    (MovePrice.budget_rate hu hc S j (resetPC j S)).add (r.raise (le_max_left ..))
  have rate := (MovePrice.countBudget_rate fit).mul step
  have saving : 132*gamma c + max 0 ρ ≤ 1-alpha c :=
    (MovePrice.margin fit).le.trans
      (sub_le_sub_left (fit.margins.order.1.trans fit.margins.order.2).le _)
  have hr := sub_nonneg.mpr fit.alpha_lt_one.le
  have spill := (bank_rate c).raise hr
  exact spill.add ((((block_rate hc j 3).raise hr).add (rate.raise saving)).add spill)

theorem line (h : P.size ≤ F) (pc l : ℕ) :
    QueryRAM.charge P pc 0 l ≤ block F pc l := by
  have a : (max P pc).size ≤ F+pc := by
    have := Setup.size_self pc
    rw [max_def];split <;> omega
  rw [QueryRAM.charge,DenomRAM.addrLen_eq]
  unfold block
  change addressBits (max P pc) ≤ F+pc at a
  gcongr

theorem control_le (S : Program) (h : P.size ≤ F) (pc : ℕ) :
    MoveStream.controlCost P pc S ≤ control S pc F :=
  Nat.add_le_add (line h _ _) (Nat.add_le_add_left h _)

theorem size (full : LinearIndependent ℚ A.col) (r : MoveLaunch.Ready c A t x a s) :
    let L := (cvpBits A t).length
    let k := count A x c
    let P := MoveReserve.next (output A x a) k n
    P.size ≤ addr n L ∧
      (MoveStream.cap P k (height A x) (replay A x n).basis).size ≤ cap c n L := by
  intro L k P
  obtain ⟨_,_,v,_⟩ := r.previous
  have w : P.size ≤ addr n L := MoveReserve.enough.trans (MoveLimits.addr_le full v)
  have endAt := (MovePrice.of_replay full t x n).frontier_size (F:=addr) w c
  have d : k.size ≤ digits n L := (MoveLimits.bounds full t x c).2.2.1
  refine ⟨w,?_⟩
  unfold MoveStream.cap cap
  rw [max_def]
  split
  · exact d.trans (Nat.le_add_left ..)
  · exact endAt.trans (Nat.le_add_right ..)

theorem allowance {D : ℕ} (full : LinearIndependent ℚ A.col)
    (t : Fin m → ℚ) (x : Tapes n) (S : Program) (U : Cost)
    (h : D.size ≤ cap c n (cvpBits A t).length) (pc : ℕ) :
    MoveStream.allowance S U (replay A x n).basis (matrix (current A t x n))
      (Twice.inputDen A t) (height A x) (exponent A x) D pc ≤
        per c S U pc n (cvpBits A t).length := by
  unfold MoveStream.allowance
  refine Finset.sup_le fun p hp => Finset.sup_le fun o ho => ?_
  have left := (Nat.size_le.mpr (Finset.mem_range.mp hp)).trans h
  have right := (Nat.size_le.mpr (Finset.mem_range.mp ho)).trans h
  rw [MoveStream.tailCost,← Nat.add_assoc]
  exact Nat.add_le_add ((MovePrice.of_replay full t x n).one_le (F:=cap c)
    left right S U pc (resetPC pc S)) (control_le S h pc)

theorem paid (full : LinearIndependent ℚ A.col) (r : MoveLaunch.Ready c A t x a s)
    (S : Program) (U : Cost) (pc : ℕ) :
    let L := (cvpBits A t).length
    MoveBank.price S U (replay A x n).basis (matrix (current A t x n)) (Twice.inputDen A t)
      (output A x a) (height A x) (exponent A x) (count A x c) (width c n L) pc ≤
    budget c S U pc n L := by
  intro L
  obtain ⟨base,high⟩ := size full r
  have cost : MoveBank.fee (output A x a) (count A x c) n (width c n L) ≤ bank c n L := by
    unfold MoveBank.fee bank Spill.costBound
    change addressBits _ ≤ addr n L at base
    simp only [Nat.pow_eq]
    gcongr
  exact Nat.add_le_add cost (Nat.add_le_add
    (Nat.add_le_add (line high _ _) (Nat.mul_le_mul ((MovePrice.of_replay full t x n).count_le c)
      (allowance full t x S U high _))) cost)

#print axioms rate
#print axioms size
#print axioms allowance
#print axioms paid
end CVPRelease.StreamCharge
