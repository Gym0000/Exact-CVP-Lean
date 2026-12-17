import ExactCVP.ReleaseTreeHeadExample

/-! # Joint physical support and prefix bounds up to each stopped return -/

namespace CVPRelease.TreeHead

open LinftySVP.Algorithm (Memory State Program bits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber
open EndLeaf (Request)

open LinftySVP.Algorithm (Instr instructionCost space)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open scoped ENNReal

variable {d r D c : ℕ} {a : Args} {q : Request d r D c} {M : Maps (15*d) r}
    {m u v : Memory} {P : Program} {s t z : State}

variable {B : LeafPorts.Bases} {cost k n pc : ℕ} {E : Finset ℕ}
    {μ : PMF (Flow.Exit (Maps (15*d) r))}

/-- Every transition on the exhibited path has its real instruction price.
The full-path price bound also holds at every prefix of the same path. -/
def PaidPath (P : Program) (s z : State) (k n cost : ℕ) (E : Finset ℕ) : Prop :=
  ∃ states ops, MatrixDraw.Path P s k states ops ∧ states k = z ∧
    z.time = s.time + ∑ i ∈ Finset.range k, instructionCost (states i).mem (ops i) ∧
    ∑ i ∈ Finset.range k, MatrixDraw.flipCost (ops i) = n ∧
    ∀ i ≤ k, (states i).halted = false ∧ SameOutside E s.mem (states i).mem ∧
      (states i).time ≤ s.time + cost ∧
      max (states i).peak (space (states i).mem) ≤ TapeRAM.baseline s + 2*cost

theorem Trace.paid (tr : Trace P s z k n E) (live : z.halted = false)
    (pay : z.time ≤ s.time + cost) : PaidPath P s z k n cost E := by
  obtain ⟨x,op,p,last,time,coins,frame⟩ := tr
  refine ⟨x,op,p,last,time,coins,fun i hi => ?_⟩
  have runEnd : z ∈ (run P (k-i) (x i)).support := by
    have path := p
    rw [← Nat.add_sub_of_le hi] at path
    have endp := path.drop.support le_rfl
    change x (i+(k-i)) ∈ _ at endp
    rw [Nat.add_sub_of_le hi,last] at endp
    exact endp
  have bound := (FasterSVP.RAM.run_mono _ _ _ _ runEnd).1.trans pay
  have growth := TapeRAM.run_growth (p.support hi)
  refine ⟨?_,frame i hi,bound,?_⟩
  · rcases lt_or_eq_of_le hi with lt | rfl
    · exact p.live _ lt
    · rw [last,live]
  · change TapeRAM.baseline (x i) ≤ _
    omega

/-- A consumer needs no separate input proof or coupling of probability
laws. Its job starts at the very next PC on every supported exit. -/
structure Joint (a : Args) (q : Request d r D c) (B : LeafPorts.Bases)
    (pc fuel cost : ℕ) (E : Finset ℕ) (P : Program) (s : State)
    (μ : PMF (Flow.Exit (Maps (15*d) r))) : Prop where
  segment : Flow.Segment P s fuel μ
  stage : FlagImage.Stage P s (fuel+cost) (CVP.Poisson.uniform (Maps (15*d) r))
    (Delivery a q B pc cost E P s) μ
  law : μ.map (fun x => read d r x.state) = MatrixDraw.law d r
  support : ∀ x ∈ μ.support, Delivery a q B pc cost E P s x.value x.state ∧
    read d r x.state = x.value ∧
    MatrixDraw.readback d r x.state = MatrixDraw.material d r a.j x.value ∧
    PaidPath P s x.state x.ticks (15*d*r) cost E

theorem Joint.of_stage (seg : Flow.Segment P s k μ)
    (stage : FlagImage.Stage P s (k+cost) (MatrixDraw.law d r) (Delivery a q B pc cost E P s) μ)
    (trace : ∀ x ∈ μ.support, Trace P s x.state x.ticks (15*d*r) E) :
    Joint a q B pc k cost E P s μ := by
  refine ⟨seg,stage,?_,?_⟩
  · rw [← stage.law]
    apply Flow.bind_on
    intro x hx
    exact congrArg PMF.pure (stage.post x hx).1.readback
  · intro x hx
    have h := (stage.post x hx).1
    exact ⟨h,h.readback,h.resident.joint,(trace x hx).paid h.live h.time⟩

theorem Joint.mass (h : Joint a q B pc k cost E P s μ) (M : Maps (15*d) r) :
    μ.map (fun x => read d r x.state) M = ((2 : ℝ≥0∞)^(15*d*r))⁻¹ := by
  rw [h.law]
  exact MatrixDraw.law_apply M

theorem Joint.possible (h : Joint a q B pc k cost E P s μ) (M : Maps (15*d) r) :
    ∃ z j, Flow.Exit.mk M z j ∈ μ.support ∧ j ≤ k ∧ z ∈ (run P j s).support ∧
      Delivery a q B pc cost E P s M z ∧ PaidPath P s z j (15*d*r) cost E := by
  have mem := MatrixDraw.law_mem M
  rw [show MatrixDraw.law d r = μ.map Flow.Exit.value from h.stage.law.symm] at mem
  obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
  exact ⟨x.state,x.ticks,hx,h.segment.bounded x hx,h.segment.physical x hx,
    (h.support x hx).1,(h.support x hx).2.2.2⟩

/-- Exactly the live high interval touched by either variant. -/
theorem high_writes {i : ℕ} (hi : 256 < i) :
    i ∈ writes (a.draw d r) ↔ a.p ≤ i ∧ i < (a.bases d r).free := by
  simp only [writes,Finset.mem_union,mem_save,MatrixDraw.mem_writes,mem_wire,LeafPorts.mem_writes]
  change _ ↔ (a.draw d r).p ≤ i ∧ i < (a.draw d r).next
  omega

theorem Cached.high_writes {i : ℕ} (hi : 256 < i) :
    i ∈ Cached.writes a d r c ↔ a.p ≤ i ∧ i < (Cached.bases a d r c).free := by
  have := Cached.grow a d r
  simp only [Cached.writes,Cached.restWrites,Finset.mem_union,mem_save,MatrixDraw.mem_writes,
    mem_wire,LeafPorts.mem_writes,Cached.mem_setup,Cached.rowWrites,ShearRAM.batchWrites,
    ShearRAM.mem_footprint,Cached.bases]
  have e : (a.draw d r).p = a.p := rfl
  omega

#print axioms Trace.paid
#print axioms Joint.of_stage
#print axioms Joint.possible
#print axioms high_writes
#print axioms Cached.high_writes
end CVPRelease.TreeHead
