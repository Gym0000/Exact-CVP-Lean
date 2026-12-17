import ExactCVP.ReleaseSpineBudgetReplay

/-!
# Uniform charges for later kernels

The same numerical envelope applies when the input, target, rank of each
emission and its supported history all vary with the two cost indices.
A zero charge may be used at sizes at which no such request exists.
-/

namespace CVPRelease.SpineBudget

open Spine (Frame)
open SpineLaw (Agreement confidence edges joint History)
open RecPlan (fair)
open ForestCost (total)
open CVP.Parameters (Cost HasRate Schedule Fits alpha gamma cold hot labels table)
open LinkRate (mul_zero_rate)
open ForestArgs (Args)

variable {p n d a m : ℕ} {A : Spec.Basis p n} {t : Fin p → ℚ} {q : ℚ}
    {back : List (Frame n)} {base : Frame n → ℕ} {D E : ℕ → ℕ}
    {c : Schedule} {ρ δ s : ℝ} {F T U C : Cost}

/-- All tree capacities including repetitions, expressed directly on
the batch descriptors. Equal frames would still count by occurrence. -/
theorem Counts.weighted (h : Counts n d back base) :
    let k := fun e => (emitted base e).arrivals * (emitted base e).reps
    let cap := fun e => (emitted base e).cap * (emitted base e).reps
    let reps := fun e => (emitted base e).reps
    total k (edges back) = total cap (edges back) ∧
    total k (edges back) ≤ recordLimit n d ∧ total cap (edges back) ≤ recordLimit n d ∧
    auxVolume base back = 2 * total k (edges back) + total reps (edges back) := by
  intro k cap reps
  have eq (e : Edge n) : k e = cap e := by
    have pair := emit_eq n e.2.cols e.2.result.index (base e.2)
    exact congrArg (· * (emitted base e).reps) (pair.1.trans pair.2.1.symm)
  have same : total k (edges back) = total cap (edges back) := by rw [funext eq]
  have bound : total cap (edges back) ≤ recordLimit n d :=
    (ForestCost.total_le (g := fun e => (emitted base e).slots)
      (fun _ _ => (Nat.mul_comm ..).le)).trans h.slots
  refine ⟨same,same.trans_le bound,bound,?_⟩
  have sum (es : List (Edge n)) : total (fun e => SpineBudget.volume (emitted base e)) es =
      2 * total k es + total reps es := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      have part : SpineBudget.volume (emitted base e) = k e + cap e + reps e := by
        simp only [SpineBudget.volume,items,k,cap,reps,Nat.add_mul,Nat.one_mul]
      rw [ForestCost.total_cons,ForestCost.total_cons,ForestCost.total_cons,ih,part,← eq]
      omega
  exact sum _

/-- Explicit form of the charge in terms of the imported loop price. -/
theorem charge_eq (s : Sites n) (eq : 15*d+m = n) (A : Spec.Basis p n)
    (t : Fin p → ℚ) (q : ℚ) (a : ℕ) (back : List (Frame n)) (h : History) (u : ℕ) :
    let fee := fun (site : Site) (x : Args) =>
      ForestLoop.price site.body x site.step site.unit site.pc
    charge s eq A t q a back h u =
      total (fun e => fee (s.aux e) (emitted s.base e)) (edges back) +
      fee s.main (original A q d a s.addr) + scans h * u + requestBits eq A t q back h := by
  simp only [charge,Site.price_eq]

/-- Any fixed number of rate-zero work units can be charged per
controller item and per scanned child, even on a losing history. -/
theorem Payment.weighted (payable : Payment A t q d a back)
    {h : History} (mem : h ∈ (joint fair A t (confidence n) back).support)
    (base : Frame n → ℕ) (addr unit : ℕ) :
    measure base back (original A q d a addr) h * unit ≤ budget n d a * unit :=
  Nat.mul_le_mul_right unit ((payable.histories h mem).2 base addr)

/-- An arbitrary cost function bounded on each nonzero observation by
the work of some actual backward request. No schedule success premise
or assumption relating different observations is used. -/
def Measured (D E : ℕ → ℕ) (U C : Cost) : Prop :=
  ∀ n L, C n L ≠ 0 → ∃ (p : ℕ) (A : Spec.Basis p n) (t : Fin p → ℚ) (q : ℚ)
    (back : List (Frame n)) (h : History) (base : Frame n → ℕ) (addr : ℕ),
      0 < q ∧ GridSolve.allowed A (D n) q = true ∧
      Agreement A t q (confidence n) back ∧ h ∈ (joint fair A t (confidence n) back).support ∧
      C n L ≤ measure base back (original A q (D n) (E n) addr) h * U n L

theorem measured_rate (red : Reduction D E s) (hu : HasRate U 0) (hc : Measured D E U C) :
    HasRate C (1-s) := by
  apply charge_rate red hu
  intro n L
  by_cases zero : C n L = 0
  · exact zero.trans_le (Nat.zero_le _)
  obtain ⟨_,_,_,_,_,_,base,addr,pos,ok,law,mem,price⟩ := hc n L zero
  exact price.trans ((payment law pos ok (E n)).weighted mem base addr _)

theorem measured_direct (fit : Fits c ρ δ) (hu : HasRate U 0)
    (hc : Measured (cold c) (fun n => n-labels c n) U C) :
    HasRate C (1-alpha c) := measured_rate (direct_reduction fit) hu hc

theorem measured_hot (fit : Fits c ρ δ) (hu : HasRate U 0)
    (hc : Measured (hot c) table U C) :
    HasRate C (1-gamma c) := measured_rate (hot_reduction fit) hu hc

/-- Rates of the two independent numeric indices of a consumer, the
auxiliary total at the stronger saving, and the common finite tape. -/
theorem units (red : Reduction D E s) (hu : HasRate U 0) :
    HasRate (fun n L => rowLimit n (D n) * U n L) (1-16*s) ∧
    HasRate (fun n L => recordLimit n (D n) * 3 * U n L) (1-16*s) ∧
    HasRate (fun n L => recordLimit n (D n) * tapeUnit n L) (1-16*s) ∧
    HasRate (fun n L => listVolume n (D n) (E n) * U n L) (1-s) ∧
    HasRate (fun n L => budget n (D n) (E n) * tapeUnit n L) (1-s) ∧
    HasRate (fun n L => (budget n (D n) (E n) * U n L).size) 0 :=
  ⟨mul_zero_rate red.rowLimit_rate hu,
   mul_zero_rate (mul_zero_rate red.recordLimit_rate (LinkRate.const_rate 3)) hu,
   mul_zero_rate red.recordLimit_rate tapeUnit_rate,
   mul_zero_rate red.listVolume_rate hu,envelope_rate red tapeUnit_rate,
   LinkRate.addressBits_rate (envelope_rate red hu)⟩

/-- A controller with independent rate-zero placement and per-item
bounds has the single-request exponent at every original wire length. -/
theorem controller_envelope (red : Reduction D E s) (hf : HasRate F 0) (ht : HasRate T 0) :
    HasRate (envelope D E (perItem F T)) (1-s) ∧
    ∀ n L p (A : Spec.Basis p n) (t : Fin p → ℚ) (q margin : ℚ) (back : List (Frame n)),
      Original A t q margin (D n) (E n) L back →
      Priced A t q margin (D n) (E n) L back F T (envelope D E (perItem F T) n L) := by
  refine ⟨envelope_rate red (perItem_rate hf ht),?_⟩
  intro n L p A t q margin back cert
  have small : E n ≤ n := (Nat.le_add_right _ _).trans ((red.cap n).trans (Nat.sub_le ..))
  exact priced cert small F T

end CVPRelease.SpineBudget
