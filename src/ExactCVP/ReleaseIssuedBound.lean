import ExactCVP.ReleaseIssuedRegisters

/-! # Uniform costs over the possible plans at one tape height -/

namespace CVPRelease.Issued

open LinftySVP.Algorithm (Program State bits)
open Spec (Basis svpBits)
open MatVec (Mat)
open Simulation (Mark)
open CVPRelease.Flow (Exit)
open QueryRAM (inputBits tableBits)
open ShortBits (cap)
open SvcRate (queryWidth)
open CVP.Parameters (Cost)

variable {m n p b q r height : ℕ} {A : Basis m n} {c : NetTape.Call m n}
    {tape : NetTape.Tape n height} {e : ℤ} {X : Mat m n} {H S : Program}
    {s : State} {μ : PMF (Exit Mark)} {τ : Cost}

/-- The movement program bounds every matrix entry and the signed multiplier
before a guest is run. -/
theorem ask_width (ask : NetTape.prepare A height tape = .ask c) :
    inputBits e X c.change ≤ bits e + tableBits X + height + 17 ∧
      bits c.multiplier ≤ height + 1 := by
  obtain ⟨u,pos,width,z,prep,_,small⟩ := NetTape.prepare_witness A ask
  let : NeZero u := ⟨pos.ne'⟩
  have mat := (Rect.prepare_some_iff A).mp prep
  have bd : tableBits c.change ≤ height + 17 := by
    refine Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_
    exact (Nat.size_le_size (Rect.change_bound mat.2.1 i j)).trans width
  refine ⟨?_, Nat.size_le.mpr small⟩
  unfold inputBits
  omega

theorem hostPoly_mono {P I m n w f w' f' : ℕ} (hw : w ≤ w') (hf : f ≤ f') :
    hostPoly P I m n w f ≤ hostPoly P I m n w' f' := by
  simp only [hostPoly,QueryRAM.pricePoly,setupPoly,addressPoly,lengthPoly,QueryRAM.wirePoly,
    QueryRAM.tickPoly,QueryRAM.wordPoly]
  gcongr

theorem frontier_mono {l k : ℕ} (hl : l ≤ k) : frontier p l ≤ frontier p k := by
  unfold frontier dst out cap
  gcongr

/-- A common price depending on original inputs and placement. The service
uses the maximum over all shorter wire lengths, allowing nonmonotone clocks. -/
noncomputable def allowance (S : Program) (τ : Cost) (A : Basis m n) (X : Mat m n)
    (e : ℤ) (height p pc : ℕ) :=
  let k := (svpBits A).length + height
  let l := queryWidth k
  hostPoly p.size pc.size m n (bits e + tableBits X + height + 17) (height + 1) +
    Decode.price (frontier p l) p (pc+137) S.length l (Rect.queryCap τ n k)

theorem Answered.bound (h : Answered H S s b q r p e X A height c τ μ)
    (ask : NetTape.prepare A height tape = .ask c) :
    let l := (svpBits c.query).length
    price p s.pc S.length m n (inputBits e X c.change) (bits c.multiplier) l (τ n l) ≤
      allowance S τ A X e height p s.pc := by
  obtain ⟨hw,hf⟩ := ask_width (X := X) (e := e) ask
  have width : (svpBits c.query).length ≤ queryWidth ((svpBits A).length + height) := h.length
  exact h.execution.polynomial.trans (Nat.add_le_add (hostPoly_mono hw hf)
    (SvcRate.price_mono (frontier_mono width) le_rfl le_rfl le_rfl width
      (SvcRate.le_queryCap τ n width)))

#print axioms ask_width
#print axioms hostPoly_mono
#print axioms Answered.bound

end CVPRelease.Issued
