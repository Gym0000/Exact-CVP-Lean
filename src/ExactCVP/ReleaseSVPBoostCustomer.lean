import ExactCVP.ReleaseSVPBoostBatch
import ExactCVP.ReleaseSVPBoostAmplify

/-!
# Physical SVP batch customer

The mathematical projection of the segment remembers each observation.
The physical machine may overwrite the array on the next call. The
selector reads the supplied return snapshots, with a streaming equivalent
for fixed ties. No final write of the minimum is assumed.
-/

namespace CVPRelease.SVPBoost

open Guest CVPRelease.Flow Simulation
open Spec (Basis Coeff Shortest svpBits)
open LinftySVP.Algorithm (Program State run run_add peak_le_initial_plus_twice_elapsed)
open scoped ENNReal

variable {α : Type} {H S : Program} {F p out d m n T k j : ℕ} {s t : State} {x : List Bool}
  {Q : Basis m n} {es : Shots n} {e : Exit (Reply n)} {μ : PMF (Exit (Shots n))}

def chooseWords (Q : Basis m n) (pos : 0 < n) (rule : Tape n → Tie n) (d : ℕ)
    (cells : List (ℕ → ℤ)) : Coeff n :=
  let xs := cells.map (readWords n d)
  select Q pos (rule xs) xs

theorem stream_eq (Q : Basis m n) (pos : 0 < n) (tie : Tie n) (d : ℕ)
    (cells : List (ℕ → ℤ)) :
    chooseWords Q pos (fun _ => tie) d cells =
      cells.foldl (fun a v => consume Q tie a d v) (fallback Q pos tie) := by
  rw [chooseWords, select, scan, List.foldl_map]
  rfl

private theorem follow {a b c : State} {l r : ℕ}
    (first : b ∈ (run H l a).support) (last : c ∈ (run H r b).support) :
    c ∈ (run H (l+r) a).support := by
  rw [run_add]
  exact (PMF.mem_support_bind_iff ..).mpr ⟨b, first, last⟩

theorem Chain.path (h : Chain H S F p out d n x T s k es t j) :
    t ∈ (run H j s).support := by
  induction h with
  | nil => exact (PMF.mem_support_pure_iff ..).mpr rfl
  | cons _ _ r he again _ ih =>
    exact follow (r.asSegment.1.physical _ he) (follow
      (show _ ∈ (run H 1 _).support by rw [show run H 1 _ = PMF.pure _ from again.span.run]; simp) ih)

/-- Locate a winning reply along the same supported path as the final
state. The three durations partition the actual elapsed tick count. -/
theorem Chain.locate (h : Chain H S F p out d n x T s k es t j)
    (mem : e ∈ es) {z : Coeff n} (hz : e.value = some z) :
    ∃ l b : ℕ, ∃ a : State, j = l + e.ticks + b ∧ a ∈ (run H l s).support ∧
      e.state ∈ (run H e.ticks a).support ∧ t ∈ (run H b e.state).support ∧
      Observed H a d (ShortBits.cap x.length) e z := by
  induction h with
  | nil => simp at mem
  | @cons s t u k j es ν f _ _ r he again tail ih =>
    have start := r.asSegment.1.physical _ he
    have reload : t ∈ (run H 1 f.state).support := by
      rw [show run H 1 f.state = PMF.pure t from again.span.run]; simp
    rcases List.mem_cons.mp mem with eq | later
    · subst f
      exact ⟨0, 1+j, s, by omega, (PMF.mem_support_pure_iff ..).mpr rfl, start,
        follow reload tail.path, observed_words r he hz⟩
    · obtain ⟨l, b, a, eq, first, mid, last, obs⟩ := ih later
      exact ⟨f.ticks + (1+l), b, a, by omega, follow start (follow reload first), mid, last, obs⟩

/-- The physical trace always returns to a live state with the original
calling convention. It records the prologue and all in-place reuses. -/
structure Returned (H S : Program) (F p out d : ℕ) (Q : Basis m n) (T k : ℕ)
    (s : State) (w : Exit (Shots n)) : Prop where
  trace : ∃ a j, Parse.Visit (Parse.window F 0) saveOps {14, 15} H s a ∧
    Chain H S F p out d n (svpBits Q) T a k w.value w.state j ∧ w.ticks = 2 + j
  ready : Ready F p out d n w.state (svpBits Q)
  next : w.state.pc = s.pc + (code S k s.pc).length
  time : w.state.time ≤ s.time + price F p s.pc S.length (svpBits Q).length T k
  peak : w.state.peak ≤ s.peak + 2 * price F p s.pc S.length (svpBits Q).length T k
  count : w.value.length = k
  observed : ∀ e ∈ w.value, e.value = readWords n d e.state.mem

structure Run (H S : Program) (F p out d : ℕ) (Q : Basis m n) (T k : ℕ)
    (s : State) (μ : PMF (Exit (Shots n))) : Prop where
  physical : Segment H s (2 + k * (Decode.ticks (svpBits Q).length T + 1)) μ
  law : μ.map replies = tapes S Q T k
  valid : ∀ w ∈ μ.support, Returned H S F p out d Q T k s w

/-- Arbitrary incoming placement in a single host. The only initial
memory conditions are those of one ordinary decoder invocation. -/
theorem call_total (pl : Placed H s.pc (code S k s.pc)) (st : Decode.Start F p out d n s (svpBits Q))
    (bounds : LinftySVP.Algorithm.EveryExecution S (svpBits Q) (T+1) T T (fun _ => True)) :
    ∃ μ, Run H S F p out d Q T k s μ := by
  rw [code] at pl
  obtain ⟨a, save, ready⟩ := save_visit st (Address.placed_left pl)
  have pc : a.pc = s.pc + 2 := save.pc
  have here : Placed H a.pc (body S k a.pc) := by rw [pc]; exact Address.placed_right pl
  obtain ⟨ν, b⟩ := batch_total here ready bounds
  have physical := b.physical.prepend (show run H 2 s = PMF.pure a from save.span.run)
  refine ⟨_, physical, ?_, ?_⟩
  · rw [PMF.map_comp]
    exact b.law
  intro w hw
  have path := physical.physical w hw
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
  have h := b.trace v hv
  have init : a.time ≤ s.time + (Parse.window F 0).unit (s.pc+2) * 2 := save.span.time
  have later := h.time
  rw [pc] at later
  have time : v.state.time ≤ s.time + price F p s.pc S.length (svpBits Q).length T k := by
    rw [price, blockPrice_eq]
    omega
  refine ⟨⟨a, v.ticks, save, h, rfl⟩, h.final_ready, ?_, time, ?_, h.length, fun _ => h.observed⟩
  · change v.state.pc = _
    rw [h.next, pc, code_length, Nat.add_assoc]
  · have peak := peak_le_initial_plus_twice_elapsed H _ s _ st.well path
    change v.state.peak ≤ s.peak + 2 * (v.state.time - s.time) at peak
    change v.state.peak ≤ _
    omega

theorem call (pl : Placed H s.pc (code S k s.pc)) (st : Decode.Start F p out d n s (svpBits Q))
    (sol : Trial S Q T) : ∃ μ, Run H S F p out d Q T k s μ := call_total pl st sol.1

/-- A proof-only view of the memory lookup functions at the successive
return instants. It does not allocate any extra cells on the RAM. -/
noncomputable def views (w : Exit (Shots n)) : List (ℕ → ℤ) := w.value.map fun e => e.state.mem

namespace Run

variable (r : Run H S F p out d Q T k s μ)
include r

theorem read_eq {w : Exit (Shots n)} (hw : w ∈ μ.support) :
    (views w).map (readWords n d) = replies w := by
  rw [views, List.map_map, replies]
  exact List.map_congr_left fun e he => ((r.valid w hw).observed e he).symm

/-- The entire observation together with the selected tuple can be passed
to any stochastic continuation. -/
theorem bind (pos : 0 < n) (rule : Tape n → Tie n) (K : Tape n → Coeff n → PMF α) :
    μ.bind (fun w => K ((views w).map (readWords n d)) (chooseWords Q pos rule d (views w))) =
    (tapes S Q T k).bind (fun xs => K xs (select Q pos (rule xs) xs)) := by
  rw [← r.law, PMF.bind_map]
  apply Flow.bind_on
  intro w hw
  simp only [chooseWords, r.read_eq hw, Function.comp_apply]

theorem selected_law (pos : 0 < n) (tie : Tie n) :
    μ.map (fun w => chooseWords Q pos (fun _ => tie) d (views w)) = output S Q T k pos tie :=
  r.bind pos (fun _ => tie) (fun _ z => PMF.pure z)

/-- The source of a winner is either the chosen column or a real array
at a recorded return with a store witness for each word. -/
theorem selected_words (pos : 0 < n) (hQ : LinearIndependent ℚ Q.col)
    (rule : Tape n → Tie n) {w : Exit (Shots n)} (hw : w ∈ μ.support) :
    let z := chooseWords Q pos rule d (views w)
    Safe Q pos z ∧ (z = fallback Q pos (rule (replies w)) ∨
      ∃ e ∈ w.value, e.value = some z ∧ ∃ l b : ℕ, ∃ a : State,
        w.ticks = l + e.ticks + b ∧ a ∈ (run H l s).support ∧
        e.state ∈ (run H e.ticks a).support ∧ w.state ∈ (run H b e.state).support ∧
        Observed H a d (ShortBits.cap (svpBits Q).length) e z) := by
  simp only [chooseWords, r.read_eq hw]
  refine ⟨select_safe Q pos _ hQ _, ?_⟩
  rcases (select_spec Q pos (rule (replies w)) (replies w)).source with hf | mem
  · exact Or.inl hf
  obtain ⟨e, he, hz⟩ := List.mem_map.mp mem
  obtain ⟨a, j, save, chain, ticks⟩ := (r.valid w hw).trace
  obtain ⟨l, b, u, len, first, mid, last, obs⟩ := chain.locate he hz
  have init : a ∈ (run H 2 s).support := by
    rw [show run H 2 s = PMF.pure a from save.span.run]; simp
  exact Or.inr ⟨e, he, hz, 2+l, b, u, by omega, follow init first, mid, last, obs⟩

theorem error_bound (pos : 0 < n) (hQ : LinearIndependent ℚ Q.col)
    (sol : Trial S Q T) (rule : Tape n → Tie n) :
    μ.toOuterMeasure {w | ¬ Shortest Q (chooseWords Q pos rule d (views w))} ≤
      ((1 : ℝ≥0∞) / 3) ^ k := by
  have h := tape_error pos hQ sol k rule
  rw [← r.law, PMF.toOuterMeasure_map_apply] at h
  refine le_trans (μ.toOuterMeasure_mono ?_) h
  rintro w ⟨bad, hw⟩
  simp only [Set.mem_ofPred_eq, chooseWords, r.read_eq hw] at bad
  exact bad

end Run

#print axioms chooseWords
#print axioms stream_eq
#print axioms follow
#print axioms Chain.path
#print axioms Run.read_eq
#print axioms Chain.locate
#print axioms call_total
#print axioms call
#print axioms Run.bind
#print axioms Run.selected_law
#print axioms Run.selected_words
#print axioms Run.error_bound

end CVPRelease.SVPBoost
