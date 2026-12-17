import ExactCVP.ReleaseIssuedExit

/-! # Specialization to a legal request produced by the movement planner -/

namespace CVPRelease.Issued

open LinftySVP.Algorithm (Program State WellFormed)
open LinftySVP.Algorithm.Structured (At)
open Spec (Basis svpBits)
open MatVec (Mat)
open Simulation (Mark)
open CVPRelease.Flow (Exit)
open scoped ENNReal

variable {m n b q r p : ℕ} {a e : ℤ} {X : Mat m n} {D : Mat n n}
  {A : Basis m n} {H S : Program} {s : State}
variable {μ : PMF (Exit Mark)}
variable {ρ : ℝ} {height : ℕ} {tape : NetTape.Tape n height} {c : NetTape.Call m n}

/-- The full-column case needs neither a wire-size premise nor supplied
execution bounds. The same physical exit witnesses the success event. -/
theorem svp (hs : Spec.ExactSVP S ρ) (lay : Layout b q r p m n)
    (entry : Entry b q r p e a X D s.mem) (pos : 0 < e) (rep : QueryRAM.Represents X e A)
    (hn : 0 < n) (full : LinearIndependent ℚ (Rect.computeQuery A D).col)
    (live : s.halted = false) (well : WellFormed s) (pl : At H s.pc (program s.pc S)) :
    let Q := Rect.computeQuery A D
    let l := (svpBits Q).length
    ∃ μ, Run H S s b q r p e a X D Q (Rect.cost hs n l) μ ∧
      (2 : ℝ≥0∞)/3 ≤ μ.toOuterMeasure {y | Decode.Success Q (dst p l) y} := by
  have rank := ShortBits.rank_cost _ full
  have trial := Rect.query_trial _ hs hn full
  obtain ⟨μ,h⟩ := total lay entry pos rep hn (by omega) live well pl trial.1
  exact ⟨μ,h,h.success full trial⟩

/-- One issued movement request. The last equality in law interprets a
future deterministic completion. This interval returns at the decoder exit. -/
structure Answered (H S : Program) (s : State) (b q r p : ℕ) (e : ℤ) (X : Mat m n)
    (A : Basis m n) (height : ℕ) (c : NetTape.Call m n)
    (τ : CVP.Parameters.Cost) (μ : PMF (Exit Mark)) : Prop where
  query : c.query = Rect.computeQuery A c.change
  pos : 0 < n
  full : LinearIndependent ℚ c.query.col
  rank : c.query.rank = n
  length : (svpBits c.query).length ≤ 8 * ((svpBits A).length + height + 1)^2
  execution : Run H S s b q r p e c.multiplier X c.change c.query
    (τ n (svpBits c.query).length) μ
  law : (μ.map (Decode.readExit n (dst p (svpBits c.query).length))).map Exit.value =
    Decode.kernel S (svpBits c.query) (τ n (svpBits c.query).length) n
  success : (2 : ℝ≥0∞)/3 ≤ μ.toOuterMeasure
    {y | Decode.Success c.query (dst p (svpBits c.query).length) y}
  answer : (μ.map (Decode.readExit n (dst p (svpBits c.query).length))).map
    (fun y => (NetTape.Plan.ask c).finish y.value) =
    NetTape.answer (NetCall.service S τ) (.ask c)
  guest : ∀ y ∈ μ.support, y.value.guest.halted = true ∧
    y.value.guest.time ≤ Rect.queryCap τ n ((svpBits A).length + height) ∧
    y.value.guest.peak ≤ Rect.queryCap τ n ((svpBits A).length + height)

theorem finish_eq (c : NetTape.Call m n) (x : Option (Spec.Coeff n)) :
    (NetTape.Plan.ask c).finish x = c.decode (NetCall.unpack x) := by
  cases x with
  | some => rfl
  | none => exact (NetTape.decode_zero c).symm

theorem Run.answer {τ : CVP.Parameters.Cost}
    (h : Run H S s b q r p e c.multiplier X c.change c.query
      (τ n (svpBits c.query).length) μ) :
    (μ.map (Decode.readExit n (dst p (svpBits c.query).length))).map
      (fun y => (NetTape.Plan.ask c).finish y.value) =
        NetTape.answer (NetCall.service S τ) (.ask c) := by
  change _ = (NetCall.service S τ c.query).map c.decode
  rw [NetCall.service, ← h.optional.2]
  simp only [PMF.map_comp, Function.comp_def, finish_eq]

/-- The planner supplies the signed factor and the entire right table.
The caller supplies the query ABI, left table, high pointer and clean bank.
No decoder descriptor, output or guest cleanup is an input. -/
theorem acceptance (hs : Spec.ExactSVP S ρ) (full : LinearIndependent ℚ A.col)
    (ask : NetTape.prepare A height tape = .ask c)
    (planned : MovePlan.Output A q s.mem (.ask c))
    (lay : Layout b q r p m n) (args : QueryRAM.Args b q r m n e s.mem)
    (left : Edge.TableAt s.mem b X) (pos : 0 < e) (rep : QueryRAM.Represents X e A)
    (base : s.mem 204 = (p : ℤ)) (matrix : s.mem 226 = (q : ℤ)) (clean : Guest.Clean p s.mem)
    (live : s.halted = false) (well : WellFormed s) (pl : At H s.pc (program s.pc S)) :
    ∃ μ, Answered H S s b q r p e X A height c (Rect.cost hs) μ := by
  obtain ⟨hn,hq,rank,len,_⟩ := NetTape.prepare_legal A full ask
  obtain ⟨_,_,factor,right,eq⟩ := planned
  have entry : Entry b q r p e c.multiplier X c.change s.mem :=
    ⟨⟨args,left,right⟩,base,factor,matrix,clean⟩
  have legal : LinearIndependent ℚ (Rect.computeQuery A c.change).col := eq ▸ hq
  obtain ⟨μ,h,ok⟩ := svp hs lay entry pos rep hn legal live well pl
  rw [← eq] at h ok
  refine ⟨μ,eq,hn,hq,rank,len,h,h.optional.2,ok,h.answer,?_⟩
  intro y hy
  apply NetTape.issued_resources A full hs ask
  rw [Rect.states, ← h.exactLaw]
  exact (PMF.mem_support_map_iff ..).mpr ⟨y,hy,rfl⟩

#print axioms svp
#print axioms Run.answer
#print axioms acceptance

end CVPRelease.Issued
