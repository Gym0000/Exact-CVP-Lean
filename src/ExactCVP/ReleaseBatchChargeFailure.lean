import ExactCVP.ReleaseBatchChargeLayout

/-! # A supported failed reduction at a real relocated batch site -/

namespace CVPRelease.BatchCharge.Boundary

open LinftySVP.Algorithm (State Program EveryExecution run run_add)
open Spec (Basis Coeff svpBits cvpBits)
open SVPBoost (Tape)
open SVPBoost.Boundary (matrix independent)
open Greedy.Boundary (reject)
open InputBounds.Boundary (outside)
open CVPRelease.Flow (Exit)
open CVP.Parameters (Cost)

/-- This guest writes a zero length header and halts. Choose a genuine
time and space bound for the specific input, even when its length is large. -/
theorem reject_trial {r : ℕ} (bs : List Bool) (pos : 0 < r) :
    ∃ b, EveryExecution reject bs (b+1) b b (fun _ => True) ∧
      none ∈ (Decode.kernel reject bs b r).support := by
  obtain ⟨b, trial, writes⟩ := Decode.Boundary.writer_trial bs [0]
  obtain ⟨v, hv⟩ := (LinftySVP.Algorithm.execute reject bs (b+1)).support_nonempty
  have header : v.mem 0 = 0 := writes v hv 0 (by decide)
  refine ⟨b, trial.1, (PMF.mem_support_map_iff ..).mpr ⟨v, hv, ?_⟩⟩
  apply (Decode.reply_none_iff pos).mpr
  rintro ⟨fs, stored, fit, _⟩
  have marked := Decode.marked_iff.mpr ⟨_, stored, fit⟩
  rw [Decode.marked, decide_eq_true_eq, header] at marked
  exact lt_irrefl _ marked.1

/-- All ranks use the same guest. The distinct projected ranks allow
one clock to serve the entire path of failed calls. -/
theorem rejected_history {m n : ℕ} (B : Basis m n) :
    let x : Greedy.Tapes n := fun _ => List.replicate (Driver.rounds n) none
    ∃ U : Cost, x ∈ (Greedy.history B (Driver.rounds n) reject U n).support ∧
      ∀ i : Fin n, let bs := svpBits (Greedy.query B x i)
        let b := U (n-i.val) bs.length
        EveryExecution reject bs (b+1) b b (fun _ => True) := by
  intro x
  choose time bounded mem using fun i : Fin n =>
    reject_trial (svpBits (Greedy.query B x i)) (SVPBoost.remaining i.isLt)
  let U : Cost := fun r _ => if h : n-r < n then time ⟨n-r, h⟩ else 0
  have eq (i : Fin n) (l : ℕ) : U (n-i.val) l = time i := by
    have lt : n-(n-i.val) < n := by omega
    unfold U
    rw [dite_eq_left lt]
    exact congrArg time (Fin.ext (by simp only; omega))
  refine ⟨U, InputBounds.history_iff.mpr ?_, ?_⟩
  · intro i
    refine ⟨List.length_replicate .., ?_⟩
    intro o ho
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp ho
    rw [Greedy.decodedCall, eq i (svpBits (Greedy.query B x i)).length]
    exact mem i
  · intro i bs b
    unfold b
    rw [eq i bs.length]
    exact bounded i

/-- Each row of an all-reject exit has its own reachable store entry.
It executes the entire store and no load, even on the last iteration. -/
theorem no_load {H S : Program} {m r f p out d base b k : ℕ} {s : State}
    {Q : Basis m r} {μ : PMF (Exit (Tape r))} {z : Exit (Tape r)}
    (h : Execution H S f p out d base b k s Q μ) (hz : z ∈ μ.support)
    (bad : z.value = List.replicate k none) (i : Fin z.value.length) :
    ∃ (u v : State) (a : ℕ), u ∈ (run H a s).support ∧ a + ShotStore.ticks r < z.ticks ∧
      ShotStore.NoLoad H u (ShotStore.ticks r) ∧ run H (ShotStore.ticks r) u = PMF.pure v ∧
      v.mem 125 = ((k - (i.val+1) : ℕ) : ℤ) ∧
      ∀ j : Fin r, v.mem (base+i.val*r+j.val) = 0 := by
  obtain ⟨a, y, first, last, ticks, start, it, value, _⟩ := h.row hz i
  have none : y.value = Option.none := by
    have listed : y.value ∈ z.value := value.symm ▸ List.get_mem z.value i
    rw [bad] at listed
    exact (List.mem_replicate.mp listed).2
  obtain ⟨e, u, v, n, he, steps, _, _, _, reload, _, _, _, _, _, store, _, saved, skip, _⟩ :=
    it.store
  refine ⟨u, v, first + (n+1), ?_, by omega, skip none, store, ?_, ?_⟩
  · rw [run_add]
    apply (PMF.mem_support_bind_iff ..).mpr
    refine ⟨a, start, ?_⟩
    rw [run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨e, he, by rw [reload, PMF.mem_support_pure_iff]⟩
  · simpa only [Nat.add_sub_cancel] using saved.left
  · rw [none] at saved
    exact saved.row

theorem fallback_failure (k : ℕ) :
    let x : Greedy.Tapes 2 := fun _ => List.replicate k none
    ¬ Projector.Ready (Greedy.replay matrix x 2).basis 2 := by
  intro x
  have miss (i : Fin 2) (z : Coeff (2-i.val)) (hz : some z ∈ x i) : z = 0 := by
    have eq : some z = none := (List.mem_replicate.mp hz).2
    cases eq
  rw [Greedy.replay_no_candidates matrix x miss 2]
  obtain ⟨u, hu⟩ := (Greedy.law matrix k reject (fun _ _ => 1)).support_nonempty
  rw [← Greedy.Boundary.reject_output matrix _ hu]
  exact ((PMF.toOuterMeasure_apply_eq_one_iff ..).mp (Greedy.Boundary.failure_mass k) hu).2

/-- In both batches all five real shots fail. The ten rows are written
over arbitrary dirt, each return reaches the random continuation at the
same site, and the failed projected minimum is still charged. -/
theorem failed_execution (dirty : Fin 2 → ℕ → ℤ) :
    let L := (cvpBits matrix outside).length
    let H := host [.halt, .halt, .halt] reject [.randBit 30, .halt]
    let x : Greedy.Tapes 2 := fun _ => List.replicate (Driver.rounds 2) none
    ∃ (U : Cost) (s : Fin 2 → State) (f p out d : Fin 2 → ℕ)
      (μ : (i : Fin 2) → PMF (Exit (Tape (2-i.val)))) (y : (i : Fin 2) → Exit (Tape (2-i.val))),
      x ∈ (Greedy.history matrix (Driver.rounds 2) reject U 2).support ∧
      ¬ Projector.Ready (Greedy.replay matrix x 2).basis 2 ∧
      (∑ i, (y i).ticks) ≤ totalTicks matrix x U ∧
      (∑ i, ((y i).state.time - (s i).time)) ≤ pathTotal matrix x reject U f p (fun _ => 3) ∧
      pathTotal matrix x reject U f p (fun _ => 3) ≤ totalPrice matrix x reject U f p (fun _ => 3) ∧
      totalPrice matrix x reject U f p (fun _ => 3) ≤
        budget reject U bufferLimit bufferLimit (fun _ _ => 3) 2 L ∧
      ∀ i : Fin 2, let Q := Greedy.query matrix x i
        Execution H reject (f i) (p i) (out i) (d i) 258 (U (2-i.val) (svpBits Q).length)
          (Driver.rounds 2) (s i) Q (μ i) ∧
        y i ∈ (μ i).support ∧ (y i).value = x i ∧
        (s i).pc = 3 ∧ (s i).time = 73 ∧
        (∀ a, 258 ≤ a → a < p i → (s i).mem a = dirty i a) ∧
        Dyn.read (y i).state.mem 258 (2-i.val) 5 = List.replicate 5 0 ∧
        H[(y i).state.pc]? = some (.randBit 30) := by
  intro L H x
  obtain ⟨U, hx, bounded⟩ := rejected_history matrix
  have path := InputBounds.history_bounds independent outside hx
  have pl : Guest.Placed H 3 (Dyn.program 3 reject) :=
    host_placed [.halt, .halt, .halt] reject [.randBit 30, .halt]
  obtain ⟨s, f, p, out, d, st, hf, hp, init⟩ := entries path pl (fun _ => 73) dirty
  have pc : (fun i => (s i).pc) = fun _ => 3 := funext fun i => (init i).1
  obtain ⟨μ, y, runs, steps, _, elapsed, prices, _, total⟩ :=
    placed_history (I := fun _ _ => 3) independent outside hx s f p out d (fun _ => 258)
      st bounded hf hp (fun i => (init i).1.le)
  rw [pc] at elapsed prices total
  refine ⟨U, s, f, p, out, d, μ, y, hx, ?_, steps, elapsed, prices, total, ?_⟩
  · exact fallback_failure (Driver.rounds 2)
  · intro i Q
    obtain ⟨exec, _, _, hy, value, read⟩ := runs i
    obtain ⟨here, time, dirt⟩ := init i
    refine ⟨exec, hy, value, here, time, dirt, ?_, ?_⟩
    · rw [List.map_replicate] at read
      exact read
    · have next := (exec.valid _ hy).1
      rw [here] at next
      let front : Program := [.halt, .halt, .halt] ++ Dyn.program 3 reject
      have addr : (y i).state.pc = front.length := by
        unfold front
        rw [List.length_append, show ([.halt, .halt, .halt] : Program).length = 3 from rfl]
        exact next
      change (front ++ [.randBit 30, .halt])[(y i).state.pc]? = _
      rw [addr, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl

#print axioms reject_trial
#print axioms rejected_history
#print axioms no_load
#print axioms fallback_failure
#print axioms failed_execution

end CVPRelease.BatchCharge.Boundary
