import ExactCVP.ReleaseTapeRAMCode

/-!
# Charged, exact return boundaries

The exit law retains the entire state, including counters. Prefix properties
hold for every supported intermediate state of the very same caller.
-/

namespace CVPRelease.TapeRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {α β : Type} {P : LinftySVP.Algorithm.Program} {s u : LinftySVP.Algorithm.State}
  {w : Window} {k j d i : ℕ} {E F : Finset ℕ} {μ : PMF α} {out : α → LinftySVP.Algorithm.State}

/-- Joint sample and physical return, at the actual elapsed instruction count. -/
noncomputable def exits (μ : PMF α) (out : α → LinftySVP.Algorithm.State) (k : ℕ) :
    PMF (Flow.Exit α) :=
  μ.map fun a => ⟨a, out a, k⟩

theorem exits_value (μ : PMF α) (out : α → LinftySVP.Algorithm.State) (k : ℕ) :
    (exits μ out k).map Flow.Exit.value = μ := by
  rw [exits, PMF.map_comp]
  exact PMF.map_id _

/-- A random call at a fixed instruction count. The clock can vary with the
sample. All restrictions on writes and operand sizes apply during execution. -/
structure Call (w : Window) (P : LinftySVP.Algorithm.Program) (s : LinftySVP.Algorithm.State)
    (k d : ℕ) (E : Finset ℕ) (μ : PMF α) (out : α → LinftySVP.Algorithm.State) : Prop where
  law : run P k s = μ.map out
  pc : ∀ a, (out a).pc = s.pc + d
  live : ∀ a, (out a).halted = false
  time : ∀ a, (out a).time ≤ s.time + w.unit P.length * k
  bounds : PrefixBounds P s k w.hi (w.env P.length).width
  writes : WritePrefix P s k E

namespace Call

variable (h : Call w P s k d E μ out)
include h

theorem segment : Flow.Segment P s k (exits μ out k) :=
  Flow.exact_run h.law le_rfl

theorem resume (extra : ℕ) :
    run P (k + extra) s = μ.bind fun a => run P extra (out a) := by
  rw [run_add, h.law, PMF.bind_map]
  rfl

theorem physical {a : α} (ha : a ∈ μ.support) : out a ∈ (run P k s).support := by
  rw [h.law]
  exact (PMF.mem_support_map_iff ..).mpr ⟨a, ha, rfl⟩

theorem frame {a : α} (ha : a ∈ μ.support) : SameOutside E s.mem (out a).mem :=
  h.writes.frame k le_rfl _ (h.physical ha)

theorem peak {a : α} (ha : a ∈ μ.support) (hw : WellFormed s) :
    (out a).peak ≤ s.peak + 2 * (w.unit P.length * k) := by
  have := peak_le_initial_plus_twice_elapsed P k s _ hw (h.physical ha)
  have := h.time a
  omega

/-- Any supported prefix can be completed to a return. In particular an
earlier halt or out-of-bounds exit is impossible, even on exceptional paths. -/
theorem prefix_return (hj : j ≤ k) (hu : u ∈ (run P j s).support) :
    ∃ a ∈ μ.support, out a ∈ (run P (k - j) u).support := by
  obtain ⟨v, hv⟩ := (run P (k - j) u).support_nonempty
  have mem : v ∈ (run P k s).support := by
    rw [← Nat.add_sub_of_le hj, run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨u, hu, hv⟩
  rw [h.law] at mem
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
  exact ⟨a, ha, hv⟩

theorem prefix_safe (hj : j ≤ k) (hu : u ∈ (run P j s).support) :
    u.halted = false ∧ SameOutside E s.mem u.mem ∧
    u.time ≤ s.time + w.unit P.length * k ∧
    (WellFormed s → u.peak ≤ s.peak + 2 * (w.unit P.length * k)) := by
  obtain ⟨a, ha, hu'⟩ := h.prefix_return hj hu
  have mono := FasterSVP.RAM.run_mono _ _ _ _ hu'
  refine ⟨?_, h.writes.frame _ hj _ hu, mono.1.trans (h.time a),
    fun hw => mono.2.trans (h.peak ha hw)⟩
  by_contra bad
  rw [run_halted _ _ _ (Bool.eq_true_of_not_eq_false bad)] at hu'
  exact bad (((PMF.mem_support_pure_iff ..).mp hu') ▸ h.live a)

/-- Further deterministic setup can precede the call without resetting
the counters, memory or continuation. -/
theorem prepend (span : Span w P.length P u s j) (pc : s.pc = u.pc + i)
    (pre : WritePrefix P u j F) :
    Call w P u (j + k) (i + d) (F ∪ E) μ out := by
  refine ⟨by rw [run_add, span.run, PMF.pure_bind, h.law], ?_, h.live, ?_,
    span.prefix.append span.run ?_, writePrefix_append span.run
      (writePrefix_mono pre Finset.subset_union_left)
      (writePrefix_mono h.writes Finset.subset_union_right)⟩
  · intro a
    rw [h.pc, pc, Nat.add_assoc]
  · intro a
    rw [Nat.mul_add]
    have := span.time
    have := h.time a
    omega
  · intro z hz
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    exact h.bounds

theorem observe (read : LinftySVP.Algorithm.State → α) (correct : ∀ a, read (out a) = a) :
    (run P k s).map read = μ := by
  rw [h.law, PMF.map_comp, show read ∘ out = id from funext correct, PMF.map_id]

end Call

/-- A prior segment can have arbitrary correlated values, PCs, times, and
durations. Only the entry preconditions on its realized exits matter. -/
noncomputable def fresh (prior : PMF (Flow.Exit α)) (ν : PMF β)
    (finish : Flow.Exit α → β → LinftySVP.Algorithm.State) (k : ℕ) :
    PMF (Flow.Exit (Flow.Exit α × β)) :=
  prior.bind fun x => ν.map fun b => ⟨(x, b), finish x b, x.ticks + k⟩

theorem fresh_segment {prior : PMF (Flow.Exit α)} {ν : PMF β}
    {finish : Flow.Exit α → β → LinftySVP.Algorithm.State}
    (first : Flow.Segment P s j prior)
    (next : ∀ x ∈ prior.support, run P k x.state = ν.map (finish x)) :
    Flow.Segment P s (j + k) (fresh prior ν finish k) := by
  let second := fun x : Flow.Exit α =>
    ν.map fun b => Flow.Exit.mk (x,b) (finish x b) k
  have path (x) (hx : x ∈ prior.support) :
      Flow.Segment P x.state k (second x) := by
    have eq : run P k x.state = (ν.map (Prod.mk x)).map
        (fun z : Flow.Exit α × β => finish x z.2) := by
      rw [next x hx, PMF.map_comp]
      rfl
    have seg := Flow.exact_run eq le_rfl
    rw [PMF.map_comp] at seg
    exact seg
  have seg := first.seq path
  simp only [Flow.sequence, second, PMF.map_comp] at seg
  exact seg

/-- Independence of the *entire* prior exit, even when its time or PC
reveals previous randomness. The new return state is allowed to depend on both. -/
theorem fresh_joint (prior : PMF (Flow.Exit α)) (ν : PMF β)
    (finish : Flow.Exit α → β → LinftySVP.Algorithm.State) (k : ℕ) :
    (fresh prior ν finish k).map Flow.Exit.value =
      prior.bind (fun x => ν.map (Prod.mk x)) := by
  simp only [fresh, PMF.map_bind, PMF.map_comp]
  rfl

theorem fresh_clock (prior : PMF (Flow.Exit α)) (ν : PMF β)
    (finish : Flow.Exit α → β → LinftySVP.Algorithm.State) (k : ℕ) :
    (fresh prior ν finish k).map (fun y =>
      ((y.value.1.ticks, y.value.1.state.time, y.value.1.state.pc), y.value.2)) =
      (prior.map fun x => (x.ticks, x.state.time, x.state.pc)).bind
        (fun obs => ν.map (Prod.mk obs)) := by
  simp only [fresh, PMF.map_bind, PMF.bind_map, PMF.map_comp]
  rfl

end CVPRelease.TapeRAM
