import ExactCVP.ReleaseTapeRAMContinuation

/-!
# Bounds for arbitrary initial counters

A caller might supply a peak smaller than its own live storage. Charge the
larger of these quantities as the initial baseline. No normalization is made
to any physical state, and the ordinary well-formed bound is recovered when
the caller has already accounted for its memory.
-/

namespace CVPRelease.TapeRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit

noncomputable def baseline (s : LinftySVP.Algorithm.State) := max s.peak (space s.mem)

variable {P : LinftySVP.Algorithm.Program} {s z : LinftySVP.Algorithm.State}
  {w : Window} {k d j : ℕ} {E : Finset ℕ} {α : Type} {μ : PMF α}
  {out : α → LinftySVP.Algorithm.State}

theorem baseline_eq (hw : WellFormed s) : baseline s = s.peak := max_eq_left hw

private theorem step_growth (hz : z ∈ (step P s).support) :
    baseline z + 2*s.time ≤ baseline s + 2*z.time := by
  unfold step FasterSVP.RAM.step at hz
  split at hz
  · obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    exact le_rfl
  split at hz
  · obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    exact le_rfl
  · obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    change max (max s.peak (space s.mem)) (space s.mem) + 2*s.time ≤
      max s.peak (space s.mem) + 2*(s.time+1)
    omega
  · rename_i r _
    obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    have growth := space_update_le s.mem r (if b then (1 : ℤ) else 0)
    have bit : bits (if b then (1 : ℤ) else 0) ≤ 1 := by cases b <;> decide
    dsimp only [baseline, FasterSVP.RAM.State.advance, FasterSVP.RAM.Instr.cost,
      bits, addressBits, space] at *
    omega
  · rename_i i _ _ _
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    have growth := exec_space_growth i s.mem s.pc
    change max (max s.peak (space (i.exec s.pc s.mem).2)) (space (i.exec s.pc s.mem).2) +
      2*s.time ≤ max s.peak (space s.mem) + 2*(s.time + instructionCost s.mem i)
    omega

theorem run_growth (hz : z ∈ (run P k s).support) :
    baseline z + 2*s.time ≤ baseline s + 2*z.time := by
  induction k generalizing s with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    exact le_rfl
  | succ k ih =>
    obtain ⟨u, hu, rest⟩ := (PMF.mem_support_bind_iff ..).mp hz
    have first := step_growth hu
    have last := ih rest
    omega

/-- All prefixes are live, have the stated write frame, and fit both
resource envelopes. This includes the endpoints and every supported path. -/
def PrefixSafe (P : LinftySVP.Algorithm.Program) (s : LinftySVP.Algorithm.State)
    (k T : ℕ) (E : Finset ℕ) : Prop :=
  ∀ j ≤ k, ∀ z ∈ (run P j s).support, z.halted = false ∧ SameOutside E s.mem z.mem ∧
    z.time ≤ s.time + T ∧ z.peak ≤ baseline s + 2*T ∧ space z.mem ≤ baseline s + 2*T

theorem Call.prefix_resources (h : Call w P s k d E μ out) :
    PrefixSafe P s k (w.unit P.length * k) E := by
  intro i hi u hu
  obtain ⟨live, fr, time, _⟩ := h.prefix_safe hi hu
  have growth := run_growth hu
  have bound : baseline u ≤ baseline s + 2*(w.unit P.length * k) := by omega
  exact ⟨live, fr, time, (le_max_left ..).trans bound, (le_max_right ..).trans bound⟩

theorem Call.return_resources (h : Call w P s k d E μ out) {a : α} (ha : a ∈ μ.support) :
    (out a).time ≤ s.time + w.unit P.length * k ∧
    (out a).peak ≤ baseline s + 2*(w.unit P.length * k) ∧
    space (out a).mem ≤ baseline s + 2*(w.unit P.length * k) :=
  (h.prefix_resources k le_rfl _ (h.physical ha)).2.2

/-- The writer has no indirect read instruction at any supported prefix,
even when adversarial data is already stored in its entire destination. -/
theorem tape_no_load {p L : ℕ} (high : 257 < p) (args : Args s.mem p L)
    (live : s.halted = false) (placed : At P s.pc (image tapeText s.pc)) :
    AtSteps P (tapeTicks L) s (fun _ i => ∀ a b, i ≠ .load a b) := by
  intro n hn u hu _ i fetch
  have inside : i ∈ image tapeText s.pc := by
    refine Pilot.B.draw_local_fetch placed ?_ hn hu fetch
    intro Q atQ y hy
    have localPath := tape_run (w := Draw.tightWindow p L high) high le_rfl args live atQ
    exact (localPath.call.prefix_safe le_rfl hy).1
  have code : image tapeText s.pc =
      [.add 208 200 201, .sub 206 208 201] ++ image Pilot.B.drawCode (s.pc+2) := rfl
  rw [code, List.mem_append] at inside
  rcases inside with first | core
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at first
    rcases first with rfl | rfl <;> simp
  · exact (Pilot.B.draw_opcode core high (L := L)
      (SameOutside.refl (RSA.RAM.Lib.rg p L) u.mem)).1

end CVPRelease.TapeRAM
