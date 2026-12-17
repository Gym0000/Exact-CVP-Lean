import ExactCVP.ReleaseDenseFeedEntry

/-!
# Independent placements and the conditional traversal caller

Each program begins with the original public words. Combining the two
laws does not identify their tapes, PCs, or machine states. A surrounding
caller is responsible for restoring the public words between calls.
-/

namespace CVPRelease.DenseFeed
open LinftySVP.Algorithm (State Memory Program)
open CVPRelease.Flow (Exit)
open FlagImage (Stage)
open Spec (Coeff)
open Truncate (pairLaw uniform)

variable {m n p q : ℕ} {d : Source m n} {o : Side}
    {H J Z : Program} {T : ℕ → ℕ} {s t u v : State}
    {μ : PMF (Exit (d.gate o).Draw)} {b : GroupEngine.Budget}

/-- Read the original tape tags back through 104, even on the abort arm. -/
def tape (d : Source m n) (o : Side) (x : Exit (d.gate o).Draw) :=
  Draw.observe (x.state.mem 104).toNat (BucketDraw.len (d.gate o).u n) x.state

theorem Call.fair (c : Call d o H s p t μ) :
    μ.map (tape d o) = Draw.fairBits (BucketDraw.len (d.gate o).u n) := by
  rw [← TapeRAM.tapeLaw_fair, ← BucketDraw.encoded_law, ← c.uniform, PMF.map_comp]
  apply congrArg (fun f => μ.map f)
  funext x
  exact (BucketDraw.encode_decode (u := (d.gate o).u) (n := n) (tape d o x)).symm

theorem map_pair {α β γ δ : Type} (a : PMF α) (b : PMF β) (f : α → γ) (g : β → δ) :
    (pairLaw a b).map (fun e => (f e.1, g e.2)) = pairLaw (a.map f) (b.map g) := by
  rw [pairLaw, pairLaw, PMF.map_bind, PMF.bind_map]
  simp only [PMF.map_comp]
  rfl

/-- Two genuinely separate uniform draws, of possibly different shapes.
No address or placement relation between the two machines is used. -/
theorem both (x : Input d s.mem) (y : Input d u.mem)
    (liveX : s.halted = false) (liveY : u.halted = false)
    (left : Guest.Placed H s.pc (program .forward p s.pc))
    (right : Guest.Placed J u.pc (program .reverse q u.pc)) :
    ∃ t v μ ν, Call d .forward H s p t μ ∧ Call d .reverse J u q v ν ∧
      (pairLaw μ ν).map (fun e => (observe d .forward e.1, observe d .reverse e.2)) =
        pairLaw (uniform (BucketDraw.Sample d.xs.length n))
          (uniform (BucketDraw.Sample d.ys.length n)) ∧
      (pairLaw μ ν).map (fun e => (tape d .forward e.1, tape d .reverse e.2)) =
        pairLaw (Draw.fairBits (BucketDraw.len d.xs.length n))
          (Draw.fairBits (BucketDraw.len d.ys.length n)) := by
  obtain ⟨t, μ, f⟩ := execute x liveX left
  obtain ⟨v, ν, r⟩ := execute y liveY right
  refine ⟨t, v, μ, ν, f, r, ?_, ?_⟩
  · rw [map_pair, f.uniform, r.uniform]
    rfl
  · rw [map_pair, f.fair, r.fair]
    rfl

/-- The original ordered reference law for one orientation. -/
noncomputable def law (d : Source m n) (o : Side) (Z : Program) (T : ℕ → ℕ) :=
  DenseCoeff.law d.c d.B d.t (d.t₁ o) (d.t₂ o) (ActualTags.bitLift d.w)
    (d.gate o).xs (d.gate o).ys Z T

/-- Interpret the remainder of a search with the draw actually read from
a supported exit. This is a semantic continuation, with no new tape. -/
noncomputable def replay (d : Source m n) (o : Side) (Z : Program) (T : ℕ → ℕ)
    (x : Exit (d.gate o).Draw) :=
  DenseCoeff.onDrawWith d.c d.B d.t (d.t₁ o) (d.t₂ o) (ActualTags.bitLift d.w)
    (d.gate o).xs (d.gate o).ys (DenseCoeff.interpret n Z T) (observe d o x)

theorem Call.replay_law (c : Call d o H s p t μ) (Z : Program) (T : ℕ → ℕ) :
    μ.bind (replay d o Z T) = law d o Z T := by
  have eq : law d o Z T = (Truncate.uniform (d.gate o).Draw).bind
      (DenseCoeff.onDrawWith d.c d.B d.t (d.t₁ o) (d.t₂ o) (ActualTags.bitLift d.w)
        (d.gate o).xs (d.gate o).ys (DenseCoeff.interpret n Z T)) := by
    unfold law DenseCoeff.law DenseCoeff.runWith
    rw [Nat.log2_eq_log_two, ← Truncate.readDraw_uniform, PMF.bind_map]
    rfl
  rw [eq, ← c.uniform, PMF.bind_map]
  rfl

theorem orient (h : d.Dense) (Z : Program) (T : ℕ → ℕ) :
    (pairLaw (law d .forward Z T) (law d .reverse Z T)).map
      (fun e => Orient.combine d.B d.t e.1 e.2) =
      Orient.law d.c d.B d.t d.w d.xs d.ys Z T := by
  rw [Orient.law, Orient.program_dense d.B d.t d.c d.w _ _ h, pairLaw, PMF.map_bind]
  simp only [PMF.map_comp]
  rfl

theorem replay_both {α : PMF (Exit (d.gate .forward).Draw)}
    {β : PMF (Exit (d.gate .reverse).Draw)}
    (h : d.Dense) (f : Call d .forward H s p t α) (r : Call d .reverse J u q v β)
    (Z : Program) (T : ℕ → ℕ) :
    (pairLaw (α.bind (replay d .forward Z T)) (β.bind (replay d .reverse Z T))).map
      (fun e => Orient.combine d.B d.t e.1 e.2) =
      Orient.law d.c d.B d.t d.w d.xs d.ys Z T := by
  rw [f.replay_law, r.replay_law, orient h]

/-- The downstream local group, tile and finish contracts are requested
only at the state returned by the real setup. -/
def Needed (d : Source m n) (o : Side) (H Z : Program) (T : ℕ → ℕ)
    (s : State) (p : ℕ) (b : GroupEngine.Budget) : Prop :=
  ∀ t, SetupRun d o H s t → GroupEngine.Needed (d.gate o) H Z T d.B d.t
    (d.t₁ o) (d.t₂ o) t p b

/-- Retain the entire GroupEngine output and express its prior memory
guarantee relative to the original machine state. -/
structure Finished (d : Source m n) (o : Side) (s t : State) (p : ℕ)
    (b : GroupEngine.Budget) (x : Option (Coeff n)) (z : State) : Prop where
  output : GroupEngine.Output (d.gate o) t p b x z
  prior : ∀ i, 265 ≤ i → i < d.F+m → z.mem i = s.mem i
  arrays : Arrays d z.mem
  zero : Edge.RowAt z.mem d.F (0 : Fin m → ℤ)

theorem engine (h : Input d s.mem) (live : s.halted = false)
    (site : Guest.Placed H s.pc (program o p s.pc))
    (room : GroupAbort.stop (d.gate o) ≤ d.F+m+b.growth)
    (task : Needed d o H Z T s p b) :
    ∃ t ν, SetupRun d o H s t ∧
      Stage H s (price d H.length p + GroupEngine.reserve (d.gate o) b)
        (law d o Z T) (Finished d o s t p b) ν ∧
      ν.map (fun y => GroupEngine.read n y.state.mem) = law d o Z T := by
  obtain ⟨t, f, here⟩ := enter h live site
  obtain ⟨α, run, _⟩ := GroupEngine.execute f.ready.input f.ready.fresh f.path.live f.well
    here room (task t f)
  have stage : Stage H t (GroupEngine.price (d.gate o) H t p b) (law d o Z T)
      (Finished d o s t p b) α := by
    refine ⟨run.segment, run.law, ?_⟩
    intro y hy
    obtain ⟨out, time⟩ := run.post y hy
    have prior (i : ℕ) (hi : 265 ≤ i) (lt : i < d.F+m) :=
      (out.prior i hi lt).trans (f.ready.high i hi)
    refine ⟨⟨out, prior, h.arrays.keep h.layout (fun i hi lt => prior i hi (by omega)), ?_⟩, time⟩
    intro i
    have le := Nat.le_add_right d.F i.val
    exact (prior _ (h.layout.high.trans le) (by omega)).trans (h.clean _ le)
  obtain ⟨ν, full⟩ := stage.before f.localRun
  have bound : setupPrice d + GroupEngine.price (d.gate o) H t p b ≤
      price d H.length p + GroupEngine.reserve (d.gate o) b := by
    rw [GroupEngine.price, ← Nat.add_assoc]
    exact Nat.add_le_add_right (price_bound f.ready here) _
  refine ⟨t, ν, f, SearchFork.weaken full bound, ?_⟩
  rw [← full.law, PMF.map, PMF.map]
  exact Flow.bind_on fun y hy => congrArg PMF.pure (full.post y hy).1.output.read_row

#print axioms Call.fair
#print axioms both
#print axioms Call.replay_law
#print axioms replay_both
#print axioms engine
end CVPRelease.DenseFeed
