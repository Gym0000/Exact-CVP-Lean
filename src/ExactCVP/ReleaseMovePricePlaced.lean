import ExactCVP.ReleaseMovePriceTotal

/-!
# Applying the prices to the existing fixed image

The general price inequalities have no guest correctness hypothesis. Here a
solver witness is used only to obtain the physical draw from its entry state.
-/

namespace CVPRelease.MovePrice

open Spec (Basis Coeff cvpBits)
open MatVec (Mat)
open LinftySVP.Algorithm (Program State WellFormed run)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVPRelease.Flow (Exit Segment)
open CVP.Parameters (Cost HasRate)
open MoveOne (cursor resetText resetWrites resetWindow resetProgram)

variable {m n P src o h u L : ℕ} {e : ℤ} {A B : Basis m n} {M : Mat m n}
  {H S : Program} {s : State} {ν : PMF (Exit (Coeff n))} {j : Exit (Coeff n)}
  {U F : Cost} {ρ : ℝ}

theorem output_size (g : MoveOne.Run H S s P src o u h e M B U ν)
    (hp : P.size ≤ F n L) : o.size ≤ F n L :=
  (Nat.size_le_size ((Nat.le_add_right ..).trans g.entry.arena.outputEnd)).trans hp

/-- The actual 13-step text restores the entry at the cursor read from
memory. The structured execution and the placed return have the same memory. -/
theorem Bounds.reset_run (b : Bounds B M e h u L)
    (g : MoveOne.Run H S s P src o u h e M B U ν) (hp : P.size ≤ F n L)
    (hj : j ∈ ν.support) (site : At H j.state.pc (resetProgram j.state.pc)) :
    let W := resetWindow P h u e B
    let next := cursor j.state.mem
    P < next ∧ next ≤ P + incrementBudget n L ∧ next.size ≤ bankBits F n L ∧
    ∃ v : State, Runs W resetText j.state.mem 13 resetWrites (fun a => a = v.mem) ∧
      QueryRAM.Returned W H j.state v resetText 13 13 resetWrites ∧
      PrefixIn resetText j.state.mem 13 resetWrites ∧
      SameOutside resetWrites j.state.mem v.mem ∧ WellFormed v ∧
      MoveOne.Entry next src o u h e M v.mem ∧ Edge.RowAt v.mem o j.value ∧
      v.time ≤ j.state.time + resetBudget F j.state.pc n L := by
  intro W next
  obtain ⟨v, ret, pc, well, entry, row, _, lt, bound⟩ := g.reset hj site
  have le : next ≤ MoveOne.limit P h B := bound.trans (MoveOne.limit_eq P h B).ge
  obtain ⟨saved, header⟩ := g.reusable hj
  obtain ⟨a, path, _⟩ := MoveOne.reset_exact (W := W) g.entry.arena saved header le le_rfl
  obtain ⟨y, mem, _, _, span⟩ := path.steps j.state rfl
  have same : v = y := by
    have seen : v ∈ (run H 13 j.state).support := by rw [ret.law, PMF.mem_support_pure_iff]
    rwa [(span H (g.result hj).live site _ le_rfl).run, PMF.mem_support_pure_iff] at seen
  have tm := ret.time
  rw [pc] at tm
  exact ⟨lt, le.trans (b.limit_le P), (Nat.size_le_size le).trans (b.limit_size hp),
    v, path.runs (by rw [same, mem]), ret, ret.pre, ret.frame, well, entry, row,
    tm.trans (Nat.add_le_add_left (b.resetCost_le hp j.state.pc) _)⟩

/-- At any placement, charge both the random draw and its deterministic
fall-through reset. The original return law and the restored entry are retained. -/
theorem Bounds.repeatable (b : Bounds B M e h u L)
    (g : MoveOne.Run H S s P src o u h e M B U ν) (hp : P.size ≤ F n L)
    (site : At H (s.pc+(MoveOne.code s.pc S).length)
      (resetProgram (s.pc+(MoveOne.code s.pc S).length))) :
    let pc := s.pc + (MoveOne.code s.pc S).length
    let price := budget S U F s.pc pc n L
    ∃ ξ : PMF (Exit (Coeff n)), Segment H s price ξ ∧ ξ.map Exit.value = ν.map Exit.value ∧
      ∀ y ∈ ξ.support, y.state.pc = pc+13 ∧ y.state.halted = false ∧
        WellFormed y.state ∧ y.state.time ≤ s.time + price ∧ Edge.RowAt y.state.mem o y.value ∧
        ∃ q, P < q ∧ q ≤ P + incrementBudget n L ∧ q.size ≤ bankBits F n L ∧
          MoveOne.Entry q src o u h e M y.state.mem := by
  intro pc price
  obtain ⟨ξ, seg, law, valid⟩ := g.repeatable site
  have bill := b.one_le hp (output_size g hp) S U s.pc pc
  refine ⟨ξ, seg.weaken bill, law, fun y hy => ?_⟩
  obtain ⟨last, live, well, tm, row, q, lt, le, ent⟩ := valid y hy
  exact ⟨last, live, well, tm.trans (Nat.add_le_add_left bill _), row, q, lt,
    le.trans (b.limit_le P), (Nat.size_le_size le).trans (b.limit_size hp), ent⟩

/-- The given Gram table represents the final basis with the original
denominator, including on every failed replay. No second matrix is needed. -/
theorem placed (hs : Spec.ExactSVP S ρ) (hf : HasRate F 0)
    (full : LinearIndependent ℚ A.col) (t : Fin m → ℚ) (x : Greedy.Tapes n) :
    let L := (cvpBits A t).length
    let B := (Greedy.replay A x n).basis
    let M := GramRebase.matrix (GramRebase.current A t x n)
    let e : ℤ := Twice.inputDen A t
    let u := Moves.gridExponent B
    let h := Moves.height B u
    let U := Rect.cost hs
    let price := costBudget S U F s.pc
    P.size ≤ F n L → MoveOne.Entry P src o u h e M s.mem → s.halted = false →
    WellFormed s → At H s.pc (MoveOne.code s.pc S) →
    HasRate price (max 0 ρ) ∧
    ∃ ν, MoveOne.Run H S s P src o u h e M B U ν ∧ Segment H s (price n L) ν ∧
      ∀ y ∈ ν.support, y.state.time ≤ s.time + price n L ∧
        y.state.peak ≤ s.peak + 2*price n L ∧
        SameOutside (MoveOne.changes P o h B) s.mem y.state.mem ∧
        P < cursor y.state.mem ∧ cursor y.state.mem ≤ P + incrementBudget n L ∧
        (cursor y.state.mem).size ≤ bankBits F n L := by
  intro L B M e u h U price hp entry live well site
  have r := GramRebase.at_stage t x full n
  have rep : QueryRAM.Represents M e B := r.entry
  have ind : LinearIndependent ℚ B.col := (Greedy.replay_represents A x full n).independent
  obtain ⟨ν, g⟩ := MoveOne.physical hs ind r.pos rep entry live well site
  have b := of_replay full t x n
  have bill := b.cost_le hp (output_size g hp) S U s.pc
  refine ⟨costBudget_rate (Rect.cost_rate hs) hf S s.pc, ν, g, g.charged.weaken bill, ?_⟩
  intro y hy
  have out := g.result hy
  obtain ⟨lt, bd, _⟩ := g.cursor hy
  have le := bd.trans (MoveOne.limit_eq P h B).ge
  exact ⟨out.time.trans (Nat.add_le_add_left bill _),
    out.peak.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ bill) _), out.frame,
    lt, le.trans (b.limit_le P), (Nat.size_le_size le).trans (b.limit_size hp)⟩

#print axioms MoveOne.code
#print axioms MoveOne.resetText
#print axioms MoveOne.resetProgram
#print axioms output_size
#print axioms Bounds.reset_run
#print axioms Bounds.repeatable
#print axioms placed

end CVPRelease.MovePrice
