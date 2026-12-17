import ExactCVP.ReleaseImageHot

/-! # Numerical obligations at the two branch entries

The conditions below range only over the actual table entries and
address ranges, the reached caller state and the scalar fee formulas.
Both instructions and the required stochastic laws are fixed.
-/
namespace CVPRelease.ReleaseImage

open LinftySVP.Algorithm (Program State Memory)
open CVP.Parameters (Schedule Cost Fits HasRate alpha)
open Spec (Basis Coeff cvpBits)
open RoundStart (core capacity baseWidth)
open Greedy (Tapes replay)
open TrialStock (atReg)
open GridRAM (PairAt)
open RoundStack (Output Start)
open FlagImage (Stage)

variable {m n F w G pc K D H : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {c : Schedule} {z s : State} {P Z : Program}
    {T : ℕ → ℕ} {growth : TrialFold.Fees} {ρ δ : ℝ}

def Cold (P Z : Program) (T : ℕ → ℕ) (c : Schedule) (A : Basis m n) (t : Fin m → ℚ)
    (x : Tapes n) (z : State) (w G : ℕ) (growth : TrialFold.Fees) (pc D : ℕ) : Prop :=
  let B := current A x
  ∀ F (s : State) q, q ∈ TrialTable.coldPairs B c →
    Start P (core c A t x z Z T w G growth) ListInvoke.direct pc F growth.direct s →
    PairAt s.mem 152 q → PairAt s.mem 154 (0,1) →
    let a := coldArgs c n F z.mem q
    let d := coldView B t z.mem
    let job := ListInvoke.request a d B t s.mem
    ∃ b, ListInvoke.Rated b .direct a d B t s P ∧
      ListSpine.ColdFee job (F+38) b.extra (F+growth.direct) b.finish w (s.pc+19) ∧
      ListInvoke.cost b .direct a d B t s ≤ D

def Paired (P Z : Program) (T : ℕ → ℕ) (K : ℕ) (c : Schedule) (A : Basis m n)
    (t : Fin m → ℚ) (x : Tapes n) (us : List (Coeff n)) (z : State)
    (w G : ℕ) (growth : TrialFold.Fees) (pc H : ℕ) : Prop :=
  let B := current A x
  ∀ F (s : State) u q, u ∈ TrialTable.coldPairs B c → q ∈ TrialTable.hotPairs B c →
    Start P (core c A t x z Z T w G growth) (HotPair.program c Z) pc F growth.trial s →
    PairAt s.mem 152 q → PairAt s.mem 156 u → PairAt s.mem 154 (CVP.Parameters.labels c n*u.1,u.2) →
    ∃ work, HotPair.Fees P Z c K B t (atReg z.mem 239) (hotArgs c n us.length F u q)
        us s work (F+growth.trial) w ∧
      HotSetup.price true (F+38) m n (cvpBits B t).length s.pc + work ≤ H

theorem direct (fit : Fits c ρ δ) (h : Source c A t x us z)
    (price : Cold P Z T c A t x z w G growth pc D) :
    RoundStack.Direct P (core c A t x z Z T w G growth) ListInvoke.direct pc D := by
  intro F s i hi e pair margin
  let q := (TrialTable.coldPairs (current A x) c)[i]'hi
  have mem : q ∈ TrialTable.coldPairs (current A x) c := List.getElem_mem _
  have input := h.directStart fit e mem pair margin
  obtain ⟨b,meter,tail,bound⟩ := price F s q mem e pair margin
  obtain ⟨μ,run⟩ := ListInvoke.cold input meter tail e.site
  refine ⟨μ,run.segment.weaken bound,run.law.trans (h.directLaw e q),?_⟩
  intro y hy
  obtain ⟨out,bill⟩ := run.post y hy
  obtain ⟨p,f,ptr,free,lo,high,room,cap,row,width,clean⟩ := out.data
  have old : RootReturn.Kept (F+38) s.mem y.state.mem := out.prior
  have base := e.entry.high
  refine ⟨⟨⟨old _ (by decide) (by omega),fun i lo hi => old _ (by omega) hi⟩,
    out.live,out.pc,p,f,ptr,free,?_,cap,clean,high,room.le,row,width⟩,
    bill.trans (Nat.add_le_add_left bound _)⟩
  change F+38+14 ≤ p at lo
  omega

theorem paired (fit : Fits c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (h : Source c A t x us z) (price : Paired P Z T K c A t x us z w G growth pc H) :
    RoundStack.Paired P (core c A t x z Z T w G growth) (HotPair.program c Z) pc H := by
  intro F s i j hi hj e pair before margin
  let u := (TrialTable.coldPairs (current A x) c)[i]'hi
  let q := (TrialTable.hotPairs (current A x) c)[j]'hj
  have left : u ∈ TrialTable.coldPairs (current A x) c := List.getElem_mem _
  have right : q ∈ TrialTable.hotPairs (current A x) c := List.getElem_mem _
  have entry := h.hotStart fit e left right pair margin
  obtain ⟨work,pay,le⟩ := price F s u q left right e pair before margin
  obtain ⟨μ,run⟩ := HotPair.trial fit calls rate entry pay e.site
  exact ⟨μ,run.segment.weaken le,run.law.trans (h.hotLaw e u q),
    fun y hy => ⟨(run.post y hy).1,(run.post y hy).2.trans (Nat.add_le_add_left le _)⟩⟩

#print axioms direct
#print axioms paired
end CVPRelease.ReleaseImage
