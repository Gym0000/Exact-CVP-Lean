import ExactCVP.ReleaseMatrixDrawRead

open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm (Memory State Program run run_add bits addressBits)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber

namespace CVPRelease.MatrixDraw

open scoped ENNReal

/-- Exactly the matrix measure used in the original-rank trial. -/
noncomputable def law (d m : ℕ) := CVP.Poisson.uniform (Maps (15*d) m)

theorem law_apply {d m : ℕ} (M : Maps (15*d) m) :
    law d m M = ((2 : ℝ≥0∞)^(15*d*m))⁻¹ := by
  change (Fintype.card (Maps (15*d) m) : ℝ≥0∞)⁻¹ = _
  rw [Front.matrix_card,Nat.cast_pow,Nat.cast_ofNat]

theorem law_mem {d m : ℕ} (M : Maps (15*d) m) : M ∈ (law d m).support :=
  Pilot.B.drawUniform_mem M

theorem law_encode (d m : ℕ) : (law d m).map encode = TapeRAM.tapeLaw (15*d*m) := by
  have eq : (TapeRAM.tapeLaw (15*d*m)).map (Front.readMatrix (15*d) m) = law d m :=
    Front.matrix_uniform _ _
  rw [← eq,PMF.map_comp,show encode ∘ Front.readMatrix (15*d) m = id from
    funext (encode_decode _ _),PMF.map_id]

/-- Reindex physical returns by the matrix they contain. -/
def finish {a : Params} (out : a.Tape → State) (M : a.Matrix) := out (encode M)

/-- A left inverse identifies every atom, even for infinite observation
spaces. Away from the physical image the point mass is zero. -/
theorem mass {d m : ℕ} {α : Type} {f : Maps (15*d) m → α} {g : α → Maps (15*d) m}
    (inv : Function.LeftInverse g f) (y : α) [Decidable (f (g y) = y)] :
    (law d m).map f y = if f (g y) = y then ((2 : ℝ≥0∞)^(15*d*m))⁻¹ else 0 := by
  split
  · rename_i eq
    exact (congrArg ((law d m).map f) eq.symm).trans
      ((GDD.Prob.map_apply_of_injective _ inv.injective (g y)).trans (law_apply _))
  · rename_i ne
    apply (PMF.apply_eq_zero_iff ..).mpr
    intro h
    obtain ⟨M,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
    exact ne (congrArg f (inv M))

namespace Execution
variable {a : Params} {P : Program} {s w : State} {out : a.Tape → State}
    (e : Execution a P s w out)
include e

theorem matrixCall :
    TapeRAM.Call a.window P s (ticks a) 108 (writes a) (law a.d a.m) (finish (a := a) out) := by
  refine ⟨?_,fun M => e.call.pc (encode M),fun M => e.call.live (encode M),
    fun M => e.call.time (encode M),e.call.bounds,e.call.writes⟩
  rw [e.call.law,← law_encode a.d a.m,PMF.map_comp]
  rfl

theorem segment : Flow.Segment P s (ticks a)
    (TapeRAM.exits (law a.d a.m) (finish (a := a) out) (ticks a)) :=
  e.matrixCall.segment

theorem resident (M : a.Matrix) : Resident a M (finish (a := a) out M).mem :=
  (e.output (encode M)).resident

theorem matrix : (run P (ticks a) s).map (readMatrix a.d a.m) = law a.d a.m :=
  e.matrixCall.observe _ (fun M => (e.resident M).read)

theorem joint :
    (run P (ticks a) s).map (readback a.d a.m) = (law a.d a.m).map (material a.d a.m a.j) := by
  rw [e.matrixCall.law,PMF.map_comp]
  exact congrArg (PMF.map · (law a.d a.m)) (funext fun M => (e.resident M).joint)

theorem tagged : (run P (ticks a) s).map (Draw.observe a.p a.area) = TapeRAM.tapeLaw a.area := by
  rw [e.matrixCall.law,PMF.map_comp,← law_encode a.d a.m]
  exact congrArg (PMF.map · (law a.d a.m)) (funext fun M => (e.resident M).tape)

theorem injective : Function.Injective (finish (a := a) out) :=
  Function.LeftInverse.injective (g := readMatrix a.d a.m) (fun M => (e.resident M).read)

theorem matrix_probability (M : a.Matrix) :
    (run P (ticks a) s).map (readMatrix a.d a.m) M = ((2 : ℝ≥0∞)^a.area)⁻¹ := by
  rw [e.matrix]
  exact law_apply M

theorem joint_probability (M : a.Matrix) :
    (run P (ticks a) s).map (readback a.d a.m) (material a.d a.m a.j M) =
      ((2 : ℝ≥0∞)^a.area)⁻¹ := by
  rw [e.joint,GDD.Prob.map_apply_of_injective _ (material_injective ..)]
  exact law_apply M

open scoped Classical in
theorem readback_mass (y : Snapshot a.d a.m) :
    (run P (ticks a) s).map (readback a.d a.m) y =
      if material a.d a.m a.j y.M = y then ((2 : ℝ≥0∞)^a.area)⁻¹ else 0 := by
  rw [e.joint]
  exact mass (f := material a.d a.m a.j) (g := Snapshot.M) (fun _ => rfl) y

open scoped Classical in
theorem state_mass (z : State) :
    run P (ticks a) s z =
      if finish (a := a) out (readMatrix a.d a.m z) = z then ((2 : ℝ≥0∞)^a.area)⁻¹ else 0 := by
  rw [e.matrixCall.law]
  exact mass (f := finish (a := a) out) (g := readMatrix a.d a.m)
    (fun M => (e.resident M).read) z

theorem support {z : State} (hz : z ∈ (run P (ticks a) s).support) :
    z = finish (a := a) out (readMatrix a.d a.m z) ∧
    Resident a (readMatrix a.d a.m z) z.mem ∧
    readback a.d a.m z = material a.d a.m a.j (readMatrix a.d a.m z) := by
  rw [e.matrixCall.law] at hz
  obtain ⟨M,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  rw [(e.resident M).read]
  exact ⟨rfl,e.resident M,(e.resident M).joint⟩

theorem resume (extra : ℕ) :
    run P (ticks a+extra) s =
      (law a.d a.m).bind fun M => run P extra (finish (a := a) out M) :=
  e.matrixCall.resume extra

end Execution

end CVPRelease.MatrixDraw
