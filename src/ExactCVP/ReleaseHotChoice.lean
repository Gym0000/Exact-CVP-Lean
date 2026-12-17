import ExactCVP.ReleaseHotSearch

/-! # Execute both lists and choose an original coefficient for a fixed tag -/
namespace CVPRelease.HotPair
open LinftySVP.Algorithm (Program State Memory)
open CVP.Parameters (Schedule Fits)
open Spec (Basis Coeff)
open SpineLaw (Rows)
open HotSetup (finish shift)
open ListHeaders (Call)
open TapeRAM (Tape)
open HotFrames (Pair free Done total wordBound)
open ActualTags (bitLift)
open FlagImage (Stage)

variable {m n p f b time space search K limit width : ℕ} {B : Basis m n} {t : Fin m → ℚ}
    {w : Tape n} {x z u : State} {c : Call} {us : Rows n} {P Z : Program}
    {σ : Schedule} {T : ℕ → ℕ} {ρ δ : ℝ}

noncomputable def chosen (σ : Schedule) (B : Basis m n) (t : Fin m → ℚ)
    (Z : Program) (T : ℕ → ℕ) (w : Tape n) (c : Call) (us : Rows n) :=
  (pairLaw B t w c us).bind fun xy => GridSolve.search B t σ Z T w xy.1 xy.2

theorem expand :
    chosen σ B t Z T w c us =
      (law .left B t w c us).bind fun xs =>
      (law .right B t w c us).bind fun ys => GridSolve.search B t σ Z T w xs ys := by
  rw [chosen,pairLaw,HotFrames.ordered,PMF.bind_bind]
  apply congrArg
  funext xs
  rw [PMF.bind_map]
  rfl

abbrev Both (z : State) (m n f H : ℕ) (w : Tape n) := Done
  (ListInvoke.warm .left) (ListInvoke.warm .right) z m (finish f m n) H
    (shift f m n) (bitLift w)

def SearchFee (P Z : Program) (σ : Schedule) (K : ℕ) (B : Basis m n) (t : Fin m → ℚ)
    (w : Tape n) (c : Call) (us : Rows n) (z : State) (f space search limit width : ℕ) : Prop :=
  let H := allowance (finish f m n) space
  ∀ xy ∈ (pairLaw B t w c us).support, ∀ u, Both z m n f H w xy u →
    let r := query σ B t w (shift f m n) xy u
    PairEnd.price r P Z K u ≤ search ∧ PairEnd.limit r ≤ limit ∧ r.inputBits+1+2 ≤ width

noncomputable def price (m n f time space search : ℕ) (z : State) :=
  let H := allowance (finish f m n) space
  total H (wordBound H z.mem) time time + search

theorem end_pc (z : State) :
    HotFrames.exitPC (ListInvoke.warm .left) (ListInvoke.warm .right) z.pc = z.pc+20979 := by
  rw [HotFrames.exitPC,ListInvoke.warm_length,ListInvoke.warm_length, Nat.add_assoc, Nat.add_assoc];rfl

theorem choose (fit : Fits σ ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (h : Setup B t w p f b us c x z) (sc : Scoring B t (finish f m n) z.mem)
    (pay : Budget P B t w p f c us z.pc time space)
    (fee : SearchFee P Z σ K B t w c us z f space search limit width)
    (site : Guest.Placed P z.pc (searchCode σ Z z.pc)) :
    ∃ μ, Stage P z (price m n f time space search z) (chosen σ B t Z T w c us)
      (Result (finish f m n) limit width Z z) μ := by
  unfold searchCode at site
  obtain ⟨ν,tables⟩ := build h pay (Compile.placed_left site)
  have tail := Compile.placed_right site
  rw [lists_length] at tail
  refine tables.follow (c:=search) (fun xy => GridSolve.search B t σ Z T w xy.1 xy.2) ?_
  intro e he out
  have mem : e.value ∈ (pairLaw B t w c us).support := by
    rw [← tables.law];exact (PMF.mem_support_map_iff ..).mpr ⟨_,he,rfl⟩
  obtain ⟨le,cap,bits⟩ := fee e.value mem e.state out
  obtain ⟨G,hd⟩ := out.result
  obtain ⟨entry,low,_⟩ := enter_search (rows:=e.value) sc hd σ
  have pc := out.pc.trans (end_pc z)
  have placed : Guest.Placed P e.state.pc (PairEnd.program e.state.pc σ Z) := by
    rw [pc];exact tail
  obtain ⟨μ,run,_⟩ := PairEnd.search fit calls rate entry out.live placed
  refine ⟨μ,run.segment.weaken le,run.law,?_⟩
  intro a ha
  exact ⟨returned hd pc low cap bits (run.post a ha).1,
    (run.post a ha).2.trans (Nat.add_le_add_left le _)⟩

#print axioms expand
#print axioms end_pc
#print axioms choose
end CVPRelease.HotPair
