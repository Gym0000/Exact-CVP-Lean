import ExactCVP.ReleaseRectKeepTag

/-! # The success tag of the real rectangle traversal -/
namespace CVPRelease.RectKeep

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RectSetup (Bank Raw Space Ports Payload rowWidth coeffWidth)
open RecoverRows (Answer)
open CVPRelease.Flow
open CVP.Parameters (Schedule Fits)
open CVP.Parameters renaming block → exponent

open CVP.Checks.AVW.Vectors (TripleIndex)
open ScheduleRAM
open Rectangle (Idx Reply Inv driver Last End ready stop)
open Adaptive (Charge)

variable {a b c d n N w K B pc : ℕ} {J : Split.IntInput a b c d}
  {l : FullTile.Locations} {H Z : Program} {T : ℕ → ℕ} {ρ δ : ℝ}
  {plan : Schedule} {s : State} {pos : 0 < N} {cap : Charge} {inv : Inv a b c N}

/-- A reported origin is tagged 1. Only an empty cache is tagged 0. -/
def tag (J : Split.IntInput a b c d) (xs : List (Reply a b c)) : ℤ :=
  if (Split.best J.cost xs).isSome then 1 else 0

theorem tag_zero (J : Split.IntInput a b c d) (xs : List (Reply a b c)) :
    tag J xs = 0 ↔ ∀ x ∈ xs, x = none := by
  rw [← Split.best_none_iff J.cost, tag]
  cases Split.best J.cost xs <;> simp

theorem tag_read {x : Exit (List (Reply a b c))} {t : State}
    (r : Last J pc x t) : t.mem 141 = tag J x.value := by
  unfold tag
  cases h : Split.best J.cost x.value with
  | none => exact r.result.usedFallback.mpr h
  | some p => exact r.result.found.mpr (by rw [h]; rfl)

/-- Retain the extraction flag in the law of the actual folded cache. -/
theorem finish_trials (step : Traverse.Step (driver H Z T J pos cap inv))
    (initial : inv (Split.schedule a b c N) s) (empty : Incumbent.Cached J none s.mem)
    (last : ∀ t, inv [] t → t.pc = pc ∧ t.halted = false)
    (site : Guest.Placed H pc (Incumbent.extractCode pc)) :
    ∃ μ : PMF (Exit (TripleIndex a b c)),
      Segment H s ((Split.schedule a b c N).length * cap.ticks + 6) μ ∧
      μ.map Exit.value = (J.search pos).law Z T ∧
      μ.map (fun x => (x.state.mem 141, x.value)) =
        ((J.search pos).outcomes Z T).map (fun xs => (tag J xs, (J.search pos).choose xs)) ∧
      ∀ y ∈ μ.support, End H Z T J pos cap inv pc s y := by
  obtain ⟨μ, walk⟩ := Traverse.walk step initial
  have act (x) (hx : x ∈ μ.support) :
      ∃ t fee, Adaptive.Move H Incumbent.extractWrites (Incumbent.finishBudget pc)
        x.state t fee ∧ Last J pc x t := by
    have path := walk.valid x hx
    obtain ⟨atPC, live⟩ := last _ (path.at_end initial)
    have here : Guest.Placed H x.state.pc (Incumbent.extractCode x.state.pc) := by
      rw [atPC]
      exact site
    obtain ⟨t, ret, move, _, out⟩ :=
      Incumbent.finish_placed (Rectangle.record path empty) live here
    rw [atPC] at move
    exact ⟨t, _, move, by rw [ret.pc, atPC], ret.live, out⟩
  obtain ⟨ν, seg, law, marked, valid⟩ := tagged_move walk.segment (J.search pos).choose
    (fun x => tag J x.value) (fun x t _ => Last J pc x t) act (fun _ _ _ => tag_read)
  have dist : μ.map Exit.value = (J.search pos).outcomes Z T :=
    walk.law.trans (Rectangle.schedule_law J pos Z T)
  rw [dist] at law
  refine ⟨ν, seg, law, ?_, ?_⟩
  · rw [← dist, PMF.map_comp]
    exact marked
  intro y hy
  obtain ⟨x, hx, fee, mv, res, ticks, val⟩ := valid y hy
  have path := walk.valid x hx
  refine ⟨⟨x, fee, path, path.at_end initial, mv, res, ticks, val⟩, ?_, ?_⟩
  · rw [val]
    exact res.result.triple
  · rw [mv.path.time]
    exact (Nat.add_le_add path.bound.2.2 mv.bound.2).trans_eq (Nat.add_assoc ..)

/-- Strengthen the placed rectangle witness before the indices are decoded. -/
theorem rectangle_trials (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (h : Rectangle.Start l J (2^exponent n) w B s)
    (here : Guest.Placed H s.pc (Rectangle.program s.pc Z)) :
    let S := J.search (Nat.two_pow_pos (exponent n))
    ∃ μ, Rectangle.Complete H Z T plan K n w B l J s μ ∧
      μ.map (fun x => (x.state.mem 141, x.value)) =
        (S.outcomes Z T).map (fun xs => (tag J xs, S.choose xs)) := by
  intro S
  have pos := Nat.two_pow_pos (exponent n)
  have shape : Positive a b c (2^exponent n) := ⟨J.ha, J.hb, J.hc, pos⟩
  unfold Rectangle.program at here
  have front := Compile.placed_left here
  have body := Compile.placed_right here
  rw [show prologueCode.length = 24 from rfl] at body
  rw [← prologue_image s.pc] at front
  obtain ⟨t, mv, st⟩ := prologue_placed shape h.descriptors h.live front
  have keep (j : ℕ) (hj : 256 < j) : t.mem j = s.mem j :=
    mv.frame _ (by rw [mem_prologueWrites]; omega)
  have initial : ready (s.pc+24) Z l J (2^exponent n) w s.mem
      (Split.schedule a b c (2^exponent n)) t :=
    ⟨by rw [Rectangle.entry, ← count_eq, ite_eq_right shape.count_pos.ne']; exact mv.next,
      st.full, ⟨0, l.pad, st.cursor, h.sources.keep keep, le_rfl, Nat.le_add_right ..,
        fun j lo _ => keep j lo, mv.live, mv.move.well h.well⟩, ⟨none, st.empty⟩⟩
  have sites := Rectangle.sites body
  obtain ⟨ν, seg, law, marked, valid⟩ := finish_trials
    (Rectangle.step fit calls rate pos h.rows h.sizes sites s.mem)
    initial st.empty (fun _ r => Rectangle.last r) sites.extract
  have run := seg.prepend mv.run_eq
  refine ⟨_, ⟨run, ?_, ?_⟩, ?_⟩
  · rw [PMF.map_comp]
    exact law
  · intro y hy
    have peak := LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed H _ s y.state h.well
      (run.physical y hy)
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    have e := valid v hv
    exact ⟨Rectangle.result e, (e.time.trans (Nat.add_le_add_right mv.paid _)).trans_eq
      (Nat.add_assoc ..), peak⟩
  · rw [PMF.map_comp]
    exact marked

#print axioms tag_zero
#print axioms finish_trials
#print axioms rectangle_trials

end CVPRelease.RectKeep

