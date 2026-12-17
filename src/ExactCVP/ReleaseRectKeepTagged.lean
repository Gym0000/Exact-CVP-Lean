import ExactCVP.ReleaseRectKeepTrials

/-! # Joint law of the exported flag, triple and decoded row -/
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

open LinftySVP.Algorithm (peak_le_initial_plus_twice_elapsed)
open CVP.Checks.AVW.Vectors (TripleIndex)

variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}
  {C : Twice.Cleared d n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b c} {h : Spec.Coeff n} {H Z : Program} {s t : State}
variable {T : ℕ → ℕ} {plan : Schedule} {K : ℕ} {ρ δ : ℝ}
  {μ ν : PMF (Exit (Answer a b c n))} {x y : Exit (Answer a b c n)}

/-- One draw of the whole ordered list of tile replies. The flag and
both components of the answer depend on this single list. -/
noncomputable def taggedLaw (Z : Program) (T : ℕ → ℕ) (C : Twice.Cleared d n)
    (R : Twice.Tables n a b c) (h : Spec.Coeff n) : PMF (ℤ × Answer a b c n) :=
  let J := R.input C h
  let S := J.search (Nat.two_pow_pos (exponent n))
  (S.outcomes Z T).map fun xs => (tag J xs, RecoverRows.answer R h (S.choose xs))

theorem decode_trials {l : FullTile.Locations} {L : RecoverRows.Bases} {w v B : ℕ}
    (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (init : RecoverRows.Start l v B C L w D R h s)
    (site : Guest.Placed H s.pc (RecoverRows.program s.pc Z)) :
    ∃ ν, RecoverRows.Complete H Z T plan K l v B C L w D R h s ν ∧
      ν.map (fun y => (y.state.mem 141, y.value)) = taggedLaw Z T C R h := by
  unfold RecoverRows.program at site
  obtain ⟨μ, search, marked⟩ :=
    rectangle_trials fit calls rate init.search (Compile.placed_left site)
  let cap := RecoverRows.budget n l.pad q c w (RecoverRows.entry s.pc Z)
  let post := fun x t (fee : Adaptive.Charge) =>
    RecoverRows.Handoff H Z l (2^exponent n) v C L w D R h s x t ∧ fee.ticks = RecoverRows.ticks n
  have step (x) (hx : x ∈ μ.support) :
      ∃ t fee, Adaptive.Move H (RecoverRows.writes L n) cap x.state t fee ∧ post x t fee := by
    have r := (search.valid x hx).1
    obtain ⟨t, e⟩ := RecoverRows.handoff init.ready init.sep r (Compile.placed_right site)
    have paid := e.decoded.paid
    rw [r.pc] at paid
    exact ⟨t, _, paid, e, rfl⟩
  have same (x t d) (r : post x t d) : t.mem 141 = x.state.mem 141 :=
    (RecoverRows.preserve init.ready.layout r.1.decoded.result.frame).2.2.2 141 le_rfl (by decide)
  obtain ⟨ν, seg, law, tagged, valid⟩ := tagged_move search.physical (RecoverRows.answer R h)
    (fun x => x.state.mem 141) post step same
  rw [search.law] at law
  refine ⟨ν, ⟨seg, law, ⟨μ, search, ?_⟩, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨x, hx, fee, _, ⟨e, eq⟩, fuel, val⟩ := valid y hy
    exact ⟨x, hx, e, by rw [fuel, eq], val⟩
  · intro y hy
    have peak := peak_le_initial_plus_twice_elapsed H _ s y.state init.search.well
      (seg.physical y hy)
    obtain ⟨x, hx, fee, mv, _, _, _⟩ := valid y hy
    refine ⟨?_, peak⟩
    rw [mv.path.time]
    exact (Nat.add_le_add (search.valid x hx).2.1 mv.bound.2).trans_eq (Nat.add_assoc ..)
  · have eq := congrArg (fun μ => PMF.map (fun v => (v.1, RecoverRows.answer R h v.2)) μ) marked
    rw [PMF.map_comp, PMF.map_comp] at eq
    exact tagged.trans eq

/-- The ordinary RectSetup witness and the marked law share one PMF. -/
theorem setup_trials (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (raw : Raw p C D R h s.mem) (live : s.halted = false) (well : WellFormed s)
    (site : Guest.Placed H s.pc (RectSetup.program s.pc Z)) :
    ∃ ν, RectSetup.Complete H Z T plan K p C D R h s ν ∧
      ν.map (fun y => (y.state.mem 141, y.value)) = taggedLaw Z T C R h := by
  obtain ⟨t, setup, next⟩ := RectSetup.handoff raw live well site
  obtain ⟨ν, part, marked⟩ := decode_trials fit calls rate setup.ready next
  refine ⟨_, RectSetup.prepend well setup part, ?_⟩
  rw [PMF.map_comp]
  exact marked

structure Tagged (H Z : Program) (T : ℕ → ℕ) (plan : Schedule) (K : ℕ)
    (p : Bank) (C : Twice.Cleared d n) (D : RecoverRows.Arrays n a b q)
    (R : Twice.Tables n a b c) (h : Spec.Coeff n) (s : State)
    (ν : PMF (Exit (Answer a b c n))) : Prop extends Complete H Z T plan K p C D R h s ν where
  marked : ν.map (fun y => (y.state.mem 210, y.value)) = taggedLaw Z T C R h

/-- No conditioning, rejection, or successful-oracle premise. -/
theorem execute_tagged (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (r : Raw p C D R h s.mem) (live : s.halted = false) (well : WellFormed s)
    (site : Guest.Placed H s.pc (program s.pc Z)) :
    ∃ ν, Tagged H Z T plan K p C D R h s ν := by
  obtain ⟨t, entry, here, next⟩ := handoff r live site
  obtain ⟨μ, body, marked⟩ := setup_trials fit calls rate entry.ready entry.path.live
    (entry.path.well well) here
  obtain ⟨f, placed⟩ := Adaptive.select_on μ
    (fun x z => Restore H p.free c s.mem x.state z)
    (fun x hx => restore entry (body.result x hx) next)
  have seg := wrap_segment entry.path.run_eq body.physical f
    (fun x hx => (placed x hx).path.run_eq)
  rw [entry.path.pc] at seg
  refine ⟨_, ⟨seg, ?_, t, μ, f, entry, body, placed, rfl⟩, ?_⟩
  · rw [PMF.map_comp]
    exact body.joint
  · rw [PMF.map_comp, ← marked]
    exact Repeat.map_on fun x hx => Prod.ext (placed x hx).out.reported.flag rfl

theorem Tagged.observed (e : Tagged H Z T plan K p C D R h s ν) :
    let J := R.input C h
    let S := J.search (Nat.two_pow_pos (exponent n))
    ν.map (fun y => (y.state.mem 210, observe n y.state.mem)) =
      (S.outcomes Z T).map (fun xs =>
        (tag J xs, Rectangle.indices (S.choose xs), R.decode h (S.choose xs))) := by
  let f := fun v : ℤ × Answer a b c n => (v.1, Rectangle.indices v.2.1, v.2.2)
  have eq := congrArg (fun μ => PMF.map f μ) e.marked
  simp only [taggedLaw, PMF.map_comp] at eq
  refine Eq.trans ?_ eq
  exact Repeat.map_on fun y hy => Prod.ext rfl (e.toComplete.result y hy).observed

/-- The physical failure event has exactly the probability of the
all-absent list event, even when a genuine winner has all indices zero. -/
theorem Tagged.failures (e : Tagged H Z T plan K p C D R h s ν) :
    ν.toOuterMeasure {y | y.state.mem 210 = 0} =
      (((R.input C h).search (Nat.two_pow_pos (exponent n))).outcomes Z T).toOuterMeasure
        {xs | ∀ x ∈ xs, x = none} := by
  have prob := congrArg (fun μ : PMF (ℤ × Answer a b c n) =>
    μ.toOuterMeasure {v | v.1 = 0}) e.marked
  simp only [taggedLaw, PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq, tag_zero] at prob
  exact prob

#print axioms decode_trials
#print axioms setup_trials
#print axioms execute_tagged
#print axioms Tagged.observed
#print axioms Tagged.failures

end CVPRelease.RectKeep

