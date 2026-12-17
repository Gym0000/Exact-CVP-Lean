import ExactCVP.ReleaseAuxLedgerPlacement

/-! # Consumption by the original list program at arbitrary placement -/
namespace CVPRelease.AuxLedger

open LinftySVP.Algorithm (Program State bits)
open RiseLoop (free)
open ListSpine (Entry Descent desc variance law price Ready)
open AuxEntry (Job Valid plan)
open AuxSeal (args child problem ports next step last)
open RootReturn (Data)
open ForestLoop (Batch)
open FlagImage (Stage)
open SpineBudget (volume rowLimit)

variable {m n H g a b U V unit grow : ℕ} {P : Program} {D : Data m n} {s v : State}

/-- A separate numerical test on each actual job at the installed site.
The witnesses are the same descents and requests as in the two budgets. -/
def Across (D : Data m n) (H g a unit grow : ℕ) (P : Program) (s : State)
    (test : ∀ {j : Job m n}, Valid j → State → Prop) : Prop :=
  ∀ v : State, v.pc = s.pc+285 → ∀ r : Descent D H g a P s v,
    Calls r.original P unit grow test

/-- The six components and the allocation bound may be proved independently.
The PC of the inner image is the live slot PC plus the 31-instruction save.
The final two time bounds count forest items and raw slots respectively. -/
structure Inputs (D : Data m n) (H g a unit grow : ℕ) (P : Program) (s : State)
    (b U : ℕ) : Prop where
  cache : Across D H g a unit grow P s fun {j} _ u =>
    LayerCache.price j.free j.X j.y j.D (u.pc+31) ≤ U
  layer : Across D H g a unit grow P s fun {j} _ u =>
    ArrayBounds j (u.pc+31) b
  chart : Across D H g a unit grow P s fun {j} ok u =>
    AuxChart.cost j.cols j.rhs j.den j.cut_le (plan ok).next (u.pc+31+1082) ≤ U
  publish : Across D H g a unit grow P s fun {j} ok u =>
    AuxPublish.cost (problem ok) (next ok) j.cur.result.index (u.pc+31+1305)
      (j.rows.length : ℤ) ≤ U
  forest : Across D H g a unit grow P s fun {j} ok u =>
    ForestSwitch.price (args ok) j.basis j.point j.cur.variance (child ok)
      false (ports ok) P.length (u.pc+31+1353) ≤ volume (args ok)*U
  finish : Across D H g a unit grow P s fun {j} ok u =>
    AuxFinish.completionCost (Batch.fromArgs (args ok)) (step ok)
      (u.pc+31+1353+3175) m (AuxWalk.width (args ok) j.basis j.point j.cur.variance
        (child ok) (problem ok)) ≤ ((args ok).slots+1)*U
  growth : Across D H g a unit grow P s fun ok u => last ok ≤ free u.mem + grow

/-- All fields are instantiated on exactly the same reconstructed job. -/
theorem Inputs.components (h : Inputs D H g a unit grow P s b U) :
    Across D H g a unit grow P s fun ok u => Components ok P.length (u.pc+31) b U := by
  intro v pc r i hi xs u req high limit
  exact ⟨h.cache v pc r i hi xs u req high limit,h.layer v pc r i hi xs u req high limit,
    h.chart v pc r i hi xs u req high limit,h.publish v pc r i hi xs u req high limit,
    h.forest v pc r i hi xs u req high limit,h.finish v pc r i hi xs u req high limit⟩

/-- Alternatively supply the split together at a request, using any
smaller local width and local unit. No monotonicity of Request is assumed. -/
theorem inputs_of_local
    (h : Across D H g a unit grow P s fun ok u =>
      ∃ w W, w ≤ b ∧ W ≤ U ∧ Components ok P.length (u.pc+31) w W ∧
        last ok ≤ free u.mem + grow) :
    Inputs D H g a unit grow P s b U := by
  constructor <;> intro v pc r i hi xs u req high limit
  all_goals
    obtain ⟨w,W,hw,hW,c,sp⟩ := h v pc r i hi xs u req high limit
    have e := c.mono hw hW
  exacts [e.cache,e.layer,e.chart,e.publish,e.forest,e.finish,sp]

theorem Inputs.mono {w : ℕ} (h : Inputs D H g a unit grow P s w U)
    (width : w ≤ b) (worker : U ≤ V) : Inputs D H g a unit grow P s b V := by
  apply inputs_of_local
  intro v pc r i hi xs u req high limit
  exact ⟨w,U,width,worker,h.components v pc r i hi xs u req high limit,
    h.growth v pc r i hi xs u req high limit⟩

/-- The saved cache base is below the original frontier by the entry
layout, including the fourteen descriptor words. -/
theorem cache_below (entry : Entry D H g a s) : a ≤ (desc D H g a).firstFree :=
  (Nat.le_add_right ..).trans (entry.extent.trans
    ((Nat.le_add_right H 14).trans (Nat.le_add_right ..)))

/-- Package the component estimates for direct consumption at any
reachable invocation, including the deterministic prefix theorem. -/
theorem Inputs.split (h : Inputs D H g a unit grow P s b U)
    (den : bits (Twice.inputDen D.A D.t) ≤ b) (inc : grow.size ≤ b) :
    Across D H g a unit grow P s fun ok u => Split ok (free u.mem) grow P.length u b U := by
  intro v pc r i hi xs u req high limit
  have c := h.components v pc r i hi xs u req high limit
  exact ⟨c,rfl,saved_le r.original req c.layer den (cache_below r.request),inc,
    h.growth v pc r i hi xs u req high limit⟩

/-- The price uses the split D.d and the record bank starts at H+14. -/
theorem descent_budget (r : Descent D H g a P s v) (pc : v.pc = s.pc+285)
    (allowed : GridSolve.allowed D.A D.d (variance D) = true)
    (den : bits (Twice.inputDen D.A D.t) ≤ b) (inc : grow.size ≤ b)
    (room : fee n D.d b U ≤ unit) (h : Inputs D H g a unit grow P s b U) :
    AuxRequest.Budget r.original P unit grow :=
  request_budget r.original allowed den (cache_below r.request) inc room
    (h.components v pc r) (h.growth v pc r)

theorem list_budget (allowed : GridSolve.allowed D.A D.d (variance D) = true)
    (den : bits (Twice.inputDen D.A D.t) ≤ b) (inc : grow.size ≤ b)
    (room : fee n D.d b U ≤ unit) (h : Inputs D H g a unit grow P s b U) :
    ListSpine.Budget D H g a unit grow P s :=
  fun _ pc r => descent_budget r pc allowed den inc room h

/-- Accept a common larger per-item envelope while keeping the same
loop unit throughout the hypotheses and the conclusion. -/
theorem common_budget (allowed : GridSolve.allowed D.A D.d (variance D) = true)
    (den : bits (Twice.inputDen D.A D.t) ≤ b) (inc : grow.size ≤ b)
    (big : scalar b U ≤ V)
    (h : Inputs D H g a ((rowLimit n D.d+1)*V) grow P s b U) :
    ListSpine.Budget D H g a ((rowLimit n D.d+1)*V) grow P s :=
  list_budget allowed den inc (fee_le n D.d big) h

/-- Execution in the supplied host, with the physical readback law and
the postcondition for every supported output of the original program. -/
theorem run_with (entry : Entry D H g a s)
    (allowed : GridSolve.allowed D.A D.d (variance D) = true)
    (den : bits (Twice.inputDen D.A D.t) ≤ b) (inc : grow.size ≤ b)
    (room : fee n D.d b U ≤ unit) (h : Inputs D H g a unit grow P s b U)
    (site : Guest.Placed P s.pc (ListSpine.program s.pc)) :
    ∃ μ, Stage P s (price D H g a unit grow s.pc) (law D)
      (fun xs z => z.pc = s.pc+5459 ∧ Ready D H g a grow s xs z) μ ∧
      μ.map (fun e => RiseLoop.readRows (SpineLaw.rank D.A (variance D)) e.state.mem) = law D :=
  ListSpine.run positioned entry (list_budget allowed den inc room h) site

/-- The concrete loop unit uses a single original-rank row cap. -/
theorem run (entry : Entry D H g a s)
    (allowed : GridSolve.allowed D.A D.d (variance D) = true)
    (den : bits (Twice.inputDen D.A D.t) ≤ b) (inc : grow.size ≤ b)
    (h : Inputs D H g a (fee n D.d b U) grow P s b U)
    (site : Guest.Placed P s.pc (ListSpine.program s.pc)) :
    ∃ μ, Stage P s (price D H g a (fee n D.d b U) grow s.pc) (law D)
      (fun xs z => z.pc = s.pc+5459 ∧ Ready D H g a grow s xs z) μ ∧
      μ.map (fun e => RiseLoop.readRows (SpineLaw.rank D.A (variance D)) e.state.mem) = law D :=
  run_with entry allowed den inc le_rfl h site

#print axioms inputs_of_local
#print axioms Inputs.mono
#print axioms Inputs.split
#print axioms descent_budget
#print axioms list_budget
#print axioms common_budget
#print axioms run_with
#print axioms run

end CVPRelease.AuxLedger
