import ExactCVP.ReleaseDecodeAccess
import ExactCVP.ReleaseDecodeSVP

/-!
# Total calls and the reply kernel

This interface can be used with an arbitrary time-bounded guest. It
retains rejection as an outcome. Projecting to the optional vector
preserves the physical state and the charged stopping time.
-/

namespace CVPRelease.Decode

open Guest CVPRelease.Flow Simulation
open LinftySVP.Algorithm (State Memory Program EveryExecution execute run bits)
open LinftySVP.Layered (AtSteps memoryAddresses)
open CVPBase.Encoding (Signed pack encode)
open Spec (Coeff)
open ShortBits (cap)
open scoped ENNReal

variable {H G : Program} {s : State} {F p out d n T C : ℕ} {x : List Bool}
  {ν : PMF (Exit Mark)} {y : Exit Mark} {g : Memory} {z : Coeff n}

/-- No success or output-validity premise, even probabilistically. -/
theorem total (pl : Placed H s.pc (code s.pc G)) (st : Start F p out d n s x)
    (bounds : EveryExecution G x (T+1) T T (fun _ => True)) :
    ∃ ν, Run H G F p out d n s x T ν := by
  have full : (execute G x (T+1)).toOuterMeasure {u | True} = 1 :=
    (PMF.toOuterMeasure_apply_eq_one_iff ..).mpr (by intro u _; trivial)
  apply call (total := fun _ => True) (correct := fun _ => True) pl st
  refine ⟨bounds, ?_⟩
  rw [full, ENNReal.div_le_iff (by norm_num) (by norm_num)]
  norm_num

theorem reply_none_iff (pos : 0 < n) :
    reply n C g = none ↔ ¬ Accepts n C g := by
  obtain ⟨fs, tail, fr⟩ := Parse.split_exists (stream C g)
  rw [reply_framed n fr, ← framed_iff pos fr]
  split <;> simp_all

private theorem canonical_le (fs : List Signed) :
    (encode (fs.map Signed.integer)).length ≤ (pack fs).length := by
  induction fs with
  | nil => exact le_rfl
  | cons f fs ih =>
    rw [List.map_cons, Wire.encode_length_cons, CVPBase.Encoding.pack_cons, List.length_append,
      Signed.wire_length]
    have width : f.integer.natAbs.size ≤ f.digits.length := CVPBase.IntegerStream.integer_width f
    omega

/-- The full canonical re-encoding fits, even when a failing solver
gives redundant high zeroes or a sign on a zero magnitude. -/
theorem reply_length (pos : 0 < n) (yes : reply n C g = some z) :
    (Spec.answer z).length ≤ C := by
  obtain ⟨fs, _, fit, words⟩ := (reply_some_iff pos).mp yes
  rw [Spec.answer, ← words, List.length_cons]
  exact (Nat.succ_le_succ (canonical_le fs)).trans fit

/-- Includes the representation costs of all coordinates, not just
a bound on the largest word. -/
theorem reply_widths (pos : 0 < n) (yes : reply n C g = some z) :
    (∑ i, (2 * bits (z i) + 2)) + 1 ≤ C := by
  have size := reply_length pos yes
  rw [Wire.answer_length] at size
  exact size

/-- Standalone raw guest observation with no host layout arguments. -/
noncomputable def kernel (G : Program) (x : List Bool) (T n : ℕ) : PMF (Option (Coeff n)) :=
  (execute G x (T+1)).map (fun u => reply n (cap x.length) u.mem)

theorem kernel_widths (pos : 0 < n) (hz : some z ∈ (kernel G x T n).support) :
    (∑ i, (2 * bits (z i) + 2)) + 1 ≤ x.length^2 := by
  obtain ⟨_, _, yes⟩ := (PMF.mem_support_map_iff ..).mp hz
  rw [← ShortBits.cap_eq]
  exact reply_widths pos yes

theorem kernel_success {m : ℕ} {A : Spec.Basis m n} (pos : 0 < n)
    (ha : LinearIndependent ℚ A.col)
    (sol : Spec.Trial G (Spec.svpBits A) T (fun _ => True)
      (fun u => ∃ z, Spec.Stores u (Spec.answer z) ∧ Spec.Shortest A z)) :
    (2 : ℝ≥0∞)/3 ≤ (kernel G (Spec.svpBits A) T n).toOuterMeasure
      {r | ∃ z, r = some z ∧ Spec.Shortest A z} := by
  rw [kernel, PMF.toOuterMeasure_map_apply]
  refine sol.2.trans ((execute G (Spec.svpBits A) (T+1)).toOuterMeasure_mono ?_)
  rintro u ⟨⟨z, stored, best⟩, _⟩
  exact ⟨z, reply_answer pos stored (ShortBits.shortest_answer_length A ha best), best⟩

/-- A continuation can take this projection of the marked exit. -/
def readExit (n d : ℕ) (y : Exit Mark) : Exit (Option (Coeff n)) :=
  ⟨observe n d y.state.mem, y.state, y.ticks⟩

namespace Run

variable (r : Run H G F p out d n s x T ν)
include r

theorem asSegment :
    Segment H s (ticks x.length T) (ν.map (readExit n d)) ∧
      (ν.map (readExit n d)).map Exit.value = kernel G x T n := by
  constructor
  · have eq : ν.map (readExit n d) =
        ν.map (fun y => Exit.mk (reply n (cap x.length) y.value.guest.mem) y.state y.ticks) := by
      rw [PMF.map, PMF.map]
      apply CVPRelease.Flow.bind_on
      intro y hy
      simp only [Function.comp_apply, readExit, r.observed hy]
    rw [eq]
    exact r.physical.map (fun a => reply n (cap x.length) a.guest.mem)
  · rw [PMF.map_comp]
    exact r.replyLaw

/-- Postprocessing by any stochastic kernel agrees exactly, including
its behavior on the rejecting outcome. -/
theorem bind_kernel {α : Type} (K : Option (Coeff n) → PMF α) :
    ν.bind (fun y => K (observe n d y.state.mem)) = (kernel G x T n).bind K := by
  rw [kernel, ← r.replyLaw, PMF.bind_map]
  rfl

theorem accepted_widths (hy : y ∈ ν.support) (ok : y.state.mem 2 = 1) :
    (∑ i : Fin n, (2 * bits (y.state.mem (d+i.val)) + 2)) + 1 ≤ x.length^2 := by
  obtain ⟨_, _, res⟩ := (r.valid y hy).result
  have yes := (r.observed hy).symm
  rw [observe, ite_eq_left ok] at yes
  rw [← ShortBits.cap_eq]
  exact reply_widths res.positive yes

theorem reject_iff (hy : y ∈ ν.support) :
    y.state.mem 2 = 0 ↔ reply n (cap x.length) y.value.guest.mem = none := by
  rw [← r.observed hy, observe]
  rcases (r.reports hy).1 with h | h <;> simp [h]

/-- The original destination and expected rank survive on every outcome.
The unused table suffix is preserved even for a failed count check. -/
theorem saved (hy : y ∈ ν.support) :
    y.state.mem 12 = ↑n ∧ y.state.mem 13 = ↑d ∧
    ∀ i, (y.state.mem 11).toNat ≤ i → i < cap x.length →
      y.state.mem (d+i) = s.mem (d+i) := by
  obtain ⟨_, _, res⟩ := (r.valid y hy).result
  obtain ⟨_, _, link⟩ := r.linked
  obtain ⟨_, _, _, _, _, _, last, _⟩ := link y hy
  have low := last.source.layout.dst
  have sep := last.source.sep
  have room := last.source.room
  refine ⟨res.expected, res.destination, ?_⟩
  intro i lo hi
  exact (r.valid y hy).frame _ (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

/-- Gate failure in the linked host, with the actual time split,
accesses and preservation of the full dirty destination interval. -/
theorem failed_gate (hy : y ∈ ν.support) (bad : y.state.mem 225 = 0) :
    y.state.mem 2 = 0 ∧ y.state.mem 11 = 0 ∧
      (∀ i < cap x.length, y.state.mem (d+i) = s.mem (d+i)) ∧
      ∃ z : Exit Mark, ∃ j ≤ 18, z.state ∈ (run H z.ticks s).support ∧
        z.state.pc = entry s.pc G.length ∧ y.ticks = z.ticks+j ∧
        run H j z.state = PMF.pure y.state ∧
        AtSteps H j z.state (fun m i => ∀ a ∈ memoryAddresses m i, a < 257) := by
  obtain ⟨_, gate, link⟩ := r.linked
  obtain ⟨z, hz, _, _, _, j, h, ticks⟩ := link y hy
  have low := h.source.layout.dst
  have same := h.frame 225 (by rw [Parse.Dynamic.mem_domain]; omega)
  obtain ⟨_, _, _, duration, fail, count, _, _, reads⟩ := h.failed_gate (same.symm.trans bad)
  exact ⟨fail, count, fun i hi => (r.saved hy).2.2 i (by rw [count]; simp) hi,
    z, j, duration, gate.physical.physical z hz, (gate.valid z hz).next, ticks, h.law, reads⟩

end Run

#print axioms total
#print axioms reply_none_iff
#print axioms reply_widths
#print axioms kernel_widths
#print axioms kernel_success
#print axioms Run.asSegment
#print axioms Run.bind_kernel
#print axioms Run.accepted_widths
#print axioms Run.reject_iff
#print axioms Run.saved
#print axioms Run.failed_gate

end CVPRelease.Decode
