import ExactCVP.ReleaseHotTrial
import ExactCVP.ReleaseOrientRate

/-! # The complete search charge at any reached right-list boundary -/
namespace CVPRelease.HotPair
open LinftySVP.Algorithm (Program State Memory bits)
open CVP.Parameters (Schedule Cost Fits HasRate gamma)
open Spec (Basis Coeff cvpBits)
open ListHeaders (Call)
open HotSetup (finish shift)
open HotFrames (free)
open TapeRAM (Tape)
open SpineLaw (Rows)
open JoinEnvelope (warmSize)

variable {m n f L K limit width space : ℕ} {B : Basis m n} {t : Fin m → ℚ}
    {w : Tape n} {z : State} {c : Call} {us : Rows n} {P Z : Program}
    {σ : Schedule} {ρ δ : ℝ} {A W : Cost}

def searchCost (σ : Schedule) (Z : Program) (K : ℕ) (W A : Cost) : Cost :=
  fun n L => PairEnd.polynomial σ (A n L) + OrientRate.fee σ Z K W A n L

theorem search_rate (fit : Fits σ ρ δ) (hw : HasRate W 0) (ha : HasRate A 0)
    (Z : Program) (K : ℕ) : HasRate (searchCost σ Z K W A) (1-gamma σ) :=
  ((PairEnd.rate σ ha).raise (by linarith only [fit.gamma_bounds.2] : 0 ≤ 1-gamma σ)).add
    (OrientRate.fee_rate fit Z K hw ha)

def Small (nDigits count : ℕ) (xs : Rows n) : Prop :=
  OrientFork.listBits xs ≤ nDigits ∧ xs.length ≤ count

theorem small_of_rows {xs : Rows n} {b N : ℕ} (len : xs.length ≤ N)
    (row : ∀ v ∈ xs, Edge.Fits b v) : Small b N xs := by
  refine ⟨?_,len⟩
  clear len
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    refine max_le (Finset.sup_le ?_) (ih fun v hv => row _ (List.mem_cons_of_mem _ hv))
    exact fun i _ => row a List.mem_cons_self i

theorem search_paid (fit : Fits σ ρ δ) (hw : HasRate W 0) (ha : HasRate A 0)
    (hn : 0 < n) (score : Scoring B t (finish f m n) z.mem)
    (dim : m ≤ W n L) (wire : (cvpBits B t).length ≤ W n L)
    (small : ∀ side, ∀ xs ∈ (law side B t w c us).support, Small (W n L) (warmSize σ n L) xs)
    (cursor : (allowance (finish f m n) space + 1).size ≤ A n L)
    (link : bits (z.mem 257) ≤ A n L)
    (pc : (z.pc+20979+18).size ≤ A n L) (host : P.length.size ≤ A n L)
    (room : allowance (finish f m n) space + 1 + OrientRate.G σ W n L ≤ limit)
    (digits : W n L + 3 ≤ width) :
    SearchFee P Z σ K B t w c us z f space (searchCost σ Z K W A n L) limit width := by
  let H := allowance (finish f m n) space
  intro xy mem u done
  obtain ⟨xs,xmem,ys,ymem,eq⟩ := (show ∃ xs ∈ (law .left B t w c us).support,
      ∃ ys ∈ (law .right B t w c us).support, (xs,ys) = xy from by
    obtain ⟨xs,h,t⟩ := (PMF.mem_support_bind_iff ..).mp mem
    exact ⟨xs,h,(PMF.mem_support_map_iff ..).mp t⟩)
  subst xy
  intro r
  have l := small .left xs xmem
  have a := small .right ys ymem
  have d : r.inputBits ≤ W n L := max_le l.1 a.1
  obtain ⟨G,out⟩ := done.result
  obtain ⟨entry,_,hi⟩ := enter_search (rows:=(xs,ys)) score out σ
  have freeLe : r.F ≤ H := hi
  have above : (r.F+1).size ≤ A n L :=
    (Nat.size_le_size (Nat.add_le_add_right freeLe 1)).trans cursor
  have fee := PairEnd.fee_positive entry hn ((Nat.size_le_size (Nat.le_succ r.F)).trans above)
    (out.anchor.symm ▸ link)
  have here : (u.pc+18).size ≤ A n L := by rw [done.pc,end_pc];exact pc
  obtain ⟨charged,cap⟩ := (OrientRate.uniform fit Z K hw ha).2.2 n L m (PairEnd.nested r)
    P (u.pc+18) rfl dim wire d l.2 a.2 here host above
  exact ⟨Nat.add_le_add fee charged,cap.trans ((Nat.add_le_add_right
    (Nat.add_le_add_right freeLe 1) _).trans room),(Nat.add_le_add_right d 3).trans digits⟩

#print axioms search_rate
#print axioms small_of_rows
#print axioms search_paid
end CVPRelease.HotPair
