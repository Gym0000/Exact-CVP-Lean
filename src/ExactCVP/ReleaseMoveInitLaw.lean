import ExactCVP.ReleaseMoveInitPhysical

/-!
# Consuming the physical request

Only the return registers and the stored change matrix are inspected by
the observation below. No tape, bin width, stride or address is supplied.
The optional reply kernel is external to the 336-instruction image.
-/

namespace CVPRelease.MoveInit

open LinftySVP.Algorithm (Memory Program State)
open CVPRelease.Flow (Exit)
open CVP.Parameters CVP.FixedMoves GDD.Prob

variable {d p n H : ℕ} {P : Program} {s : State} {A : Spec.Basis d n}
  {y : Exit (NetTape.Tape n H)} {μ : PMF (Exit (NetTape.Tape n H))}

/-- Decode the two distinct failure flags before looking at the matrix.
Register 226 supplies its actual base and 222 supplies the signed multiplier. -/
def readPlan (A : Spec.Basis d n) (read : ℕ → ℤ) : NetTape.Plan d n :=
  if read 220 = 0 then .padding else
    match KernelRAM.readChange n (read 226).toNat read with
    | none => .rejected
    | some D => .ask ⟨Rect.computeQuery A D, D, read 222⟩

theorem readPlan_eq {m : Memory} {dst : ℕ} {plan : NetTape.Plan d n}
    (base : m 226 = (dst : ℤ)) (out : MovePlan.Output A dst m plan) :
    readPlan A m = plan := by
  cases plan with
  | padding => rw [readPlan, ite_eq_left out.1]
  | rejected =>
    have change : KernelRAM.Output (n := n) dst none m := out.2
    simp only [readPlan, out.1, base, Int.toNat_natCast, change.read]
    rfl
  | ask c =>
    obtain ⟨active,flag,mul,stored,query⟩ := out
    have change : KernelRAM.Output dst (some c.change) m := ⟨flag,stored⟩
    simp only [readPlan, active, base, Int.toNat_natCast, change.read, mul, ← query]
    rfl

theorem Realized.read (h : Realized P s p A y) :
    readPlan A y.state.mem = NetTape.prepare A H y.value :=
  readPlan_eq h.stored.1.matrix h.result.2.2.1

theorem Realized.observe (h : Realized P s p A y) :
    Draw.observe p (NetTape.length n H) y.state = y.value := by
  funext i
  rw [Draw.observe,h.stored.2 i]
  cases y.value i <;> decide

theorem Realized.legal (h : Realized P s p A y) (hA : LinearIndependent ℚ A.col)
    {c : NetTape.Call d n} (issued : readPlan A y.state.mem = .ask c) :
    0 < n ∧ LinearIndependent ℚ c.query.col ∧ c.query.rank = n ∧
      (Spec.svpBits c.query).length ≤ 8 * ((Spec.svpBits A).length + H + 1) ^ 2 ∧
      Mixture.shortestReplies (point A) c.change = {v | Spec.Shortest c.query v} :=
  NetTape.prepare_legal A hA (h.read.symm.trans issued)

namespace DrawRun

variable (g : DrawRun P s p A H μ)
include g

/-- Reading just the physical tags at completion recovers the entire random tape. -/
theorem observed :
    (μ.map Exit.state).map (Draw.observe p (NetTape.length n H)) =
      Draw.fairBits (NetTape.length n H) := by
  rw [PMF.map_comp, ← g.fair, PMF.map, PMF.map]
  apply Flow.bind_on
  intro y hy
  exact congrArg PMF.pure (g.paths y hy).observe

open scoped ENNReal in
theorem tape_mass (x : NetTape.Tape n H) :
    (μ.map Exit.state).map (Draw.observe p (NetTape.length n H)) x =
      ((2 : ℝ≥0∞) ^ NetTape.length n H)⁻¹ := by
  rw [g.observed, ← TapeRAM.tapeLaw_fair]
  exact Pilot.B.drawUniform_bits x

/-- The return-state marginal suffices. The auxiliary sample and tick count
are both forgotten before preparing the external service request. -/
theorem law :
    (μ.map Exit.state).map (fun t => readPlan A t.mem) =
      (Draw.fairBits (NetTape.length n H)).map (NetTape.prepare A H) := by
  rw [← g.fair, PMF.map_comp, PMF.map_comp, PMF.map, PMF.map]
  apply Flow.bind_on
  intro y hy
  exact congrArg PMF.pure (g.paths y hy).read

theorem padding :
    eventProb ((μ.map Exit.state).map (fun t => readPlan A t.mem)) {.padding} =
      1 - ((H : ℝ) + 1)^2 / (Range.binCount H : ℝ)^2 := by
  rw [g.law, Draw.fairBits_uniform]
  exact NetTape.padding_prob A H

theorem serve (K : NetTape.Service d n) :
    ((μ.map Exit.state).bind fun t => NetTape.serve K (readPlan A t.mem)) =
      Mixture.run (Residue.paddedDraws n H 1)
        (Rect.serviceKernel A (Mixture.exactDraws n) K) H := by
  rw [← NetTape.tape_law, ← Draw.fairBits_uniform, ← g.law, PMF.bind_map (μ.map Exit.state)
    (fun t => readPlan A t.mem)]
  rfl

/-- Includes faulty answers and tied minima. No success premise on the service. -/
theorem answer (K : NetTape.Service d n) :
    ((μ.map Exit.state).bind fun t => NetTape.answer K (readPlan A t.mem)) =
      NetTape.draw A K H := by
  rw [NetTape.draw, ← Draw.fairBits_uniform, ← g.law, PMF.bind_map (μ.map Exit.state)
    (fun t => readPlan A t.mem)]
  rfl

theorem weak (S : Program) (T : Cost) :
    ((μ.map Exit.state).bind fun t => NetTape.answer (Rect.replies S T) (readPlan A t.mem)) =
      Weak.draw A S T H :=
  (g.answer _).trans (NetTape.draw_eq_weak A S T H)

theorem point_rank {S : Program} {ρ : ℝ} (hA : LinearIndependent ℚ A.col)
    (hS : Spec.ExactSVP S ρ) {v : Ambient d} (hv : v ∈ lattice A) (ne : v ≠ 0)
    (ht : Mixture.coeffCount (point A) v ≤ 2 ^ H) :
    1 / ((Weak.tax H : ℝ) * Mixture.coeffCount (point A) v) ≤
      eventProb ((μ.map Exit.state).bind fun t =>
        NetTape.answer (Rect.replies S (Rect.cost hS)) (readPlan A t.mem))
        {c | point A c = v} := by
  rw [g.answer]
  exact NetTape.point_rank A hA hS hv ne H ht

end DrawRun

#print axioms readPlan
#print axioms readPlan_eq
#print axioms Realized.legal
#print axioms DrawRun.tape_mass
#print axioms DrawRun.law
#print axioms DrawRun.padding
#print axioms DrawRun.serve
#print axioms DrawRun.weak
#print axioms DrawRun.point_rank
end CVPRelease.MoveInit
