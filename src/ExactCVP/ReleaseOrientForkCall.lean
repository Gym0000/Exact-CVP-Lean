import ExactCVP.ReleaseOrientForkLaw

/-! # Charged composition of the two paths of one fixed image -/

namespace CVPRelease.OrientFork

open LinftySVP.Algorithm (Memory Program State run bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment SameOutside Op testState testState_pc transfer
  transfer_pc transfer_mem)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)
open Spec (Basis Coeff)
open Edge (Fits RowAt TableAt ExactRun rowView)

variable {m n : ℕ}

open CVPRelease.Flow (Exit Segment)
open FlagImage (Stage)
variable {r : Request m n} {k L pc : ℕ} {body : Text} {P Z : Program} {T : ℕ → ℕ}
  {s z y : State}

variable {cap : Caps} {ν : PMF (Exit (Replies n))} {μ : PMF (Exit (Coeff n))}

theorem Paid.history {W : Window} {j : ℕ} (d : Paid W L P s y j low) (F : ℕ) :
    History P F s y j := History.of_writes d.span.run d.written (fun _ h => keep_low h F)

theorem Paid.ticks {W : Window} {j B : ℕ} {E : Finset ℕ} (_d : Paid W L P s y j E)
    (le : W.unit L * j ≤ B) : j ≤ B :=
  (Nat.le_mul_of_pos_left j (show 1 ≤ W.unit L by unfold Window.unit price; omega)).trans le

/-- On the sparse path the entire joint law is a single point, retaining
the exact duration even when the ambient program is randomized. -/
theorem SparseReturn.call (h : SparseReturn r body k L P s y)
    (clean : Guest.Clean r.stop s.mem) (cap : Caps) (Z : Program) (T : ℕ → ℕ) :
    Call r body k L cap Z T P s (PMF.pure ⟨r.choice, y, r.sparseTicks⟩) := by
  have small := h.result.small
  have frame := h.paid.frame
  have lay := h.result.raw.layout
  have tail : Guest.Clean r.stop y.mem :=
    fun i hi => (after_stop lay frame i hi).trans (clean i hi)
  have out : Output r body s r.choice y :=
    ⟨h.paid.live, h.pc, keep_writes lay frame, h.result.raw, h.result.resident tail,
      fun _ => ⟨rfl, h.result, frame⟩, fun large => (large small).elim⟩
  have hist : Intervals P r.F s y r.sparseTicks :=
    Intervals.deterministic h.paid.span.run h.paid.written (fun _ => keep_writes lay)
  refine ⟨?_, ?_, ?_⟩
  · rw [Request.cost, ite_eq_left small, Request.sparse_law small]
    have seg := (Flow.at_entry P y r.choice).prepend h.paid.span.run
    rw [PMF.pure_map, Nat.add_zero] at seg
    refine ⟨seg.weaken (h.paid.ticks (r.sparse_charge k L)), PMF.pure_map .., ?_⟩
    intro e he
    obtain rfl := (PMF.mem_support_pure_iff ..).mp he
    exact ⟨out, h.charged.time⟩
  · intro e he
    obtain rfl := (PMF.mem_support_pure_iff ..).mp he
    exact hist
  · intro _ e he
    obtain rfl := (PMF.mem_support_pure_iff ..).mp he
    exact ⟨rfl, h⟩

/-- The assumption on the clean suffix begins *after* the computed
allocation. In particular no dense contract or cleared scratch is needed. -/
theorem sparse_call (a : Raw r s.mem) (fit : Width r k) (small : r.Small)
    (clean : Guest.Clean r.stop s.mem) (live : s.halted = false)
    (put : At P s.pc (code body s.pc)) (limit : exitPC body s.pc ≤ L) :
    ∃ y, SparseReturn r body k L P s y ∧
      ∀ (cap : Caps) (Z : Program) (T : ℕ → ℕ),
        Call r body k L cap Z T P s (PMF.pure ⟨r.choice, y, r.sparseTicks⟩) := by
  obtain ⟨y, ret⟩ := sparse_placed a fit small live put limit
  exact ⟨y, ret, ret.call clean⟩

/-- Link each chronological reply to the actual comparison interval
in the same host and to the exact count added after that reply. -/
structure Continued (r : Request m n) (body : Text) (cap : Caps) (pc L : ℕ) (P : Program)
    (e : Exit (Replies n)) (u : Exit (Coeff n)) : Prop where
  packet : ∃ p : Packet n, p.values = e.value ∧ p.top ≤ cap.top ∧
    Delivered r cap.width p e.state.mem ∧ Returned r body pc cap.width L p P e.state u.state ∧
    u.ticks = e.ticks + (p.ticks m + 2) ∧ u.value = r.combine e.value

theorem DenseRun.continue_at (run : DenseRun r body cap Z T P s.pc z ν)
    (h : Routed r body k L P s z) (e : Exit (Replies n)) (he : e ∈ ν.support) :
    ∃ u, Continued r body cap s.pc L P e u := by
  have input := h.tested.raw.keep (run.frames e he).keep
  have post := (run.stage.post e he).1
  obtain ⟨p, eq, le, given⟩ := post.data
  obtain ⟨y, ret⟩ := return_placed input given post.live post.site h.placed h.limit
  exact ⟨⟨r.combine e.value, y, e.ticks+(p.ticks m+2)⟩, p, eq, le, given, ret, rfl, rfl⟩

theorem DenseRun.next (d : DenseRun r body cap Z T P s.pc z ν)
    (h : Routed r body k L P s z) (large : ¬ r.Small)
    {g : Exit (Replies n) → Exit (Coeff n)}
    (steps : ∀ e ∈ ν.support, Continued r body cap s.pc L P e (g e)) :
    Stage P z (cap.cost + r.foldCost cap.width cap.top L) (r.law Z T)
      (Output r body s) (ν.map g) := by
  rw [Request.dense_law large]
  apply append_map d.stage r.combine g
  intro e he
  obtain ⟨p, val, le, _, ret, ticks, ans⟩ := (steps e he).packet
  have keep := (keep_low h.paid.frame r.F).trans
    ((d.frames e he).keep.trans (keep_low ret.paid.frame _))
  have sol := ans.trans (congrArg r.combine val.symm)
  exact ⟨p.ticks m+2, ret.paid.ticks (fold_charge r cap.width L le), ticks,
    ret.paid.span.run, ans, ⟨ret.paid.live, ret.next, keep, ret.out.raw,
      sol.symm ▸ ret.out.result, fun small => (large small).elim,
      fun _ => ⟨p, ret.out, sol⟩⟩, (ret.charged le).time⟩

/-- Exact transport of the supplied measure. Only deterministic maps
are applied to the supported exits, with the charged prefix prepended. -/
theorem dense_call (h : Routed r body k L P s z) (large : ¬ r.Small)
    (d : DenseRun r body cap Z T P s.pc z ν) :
    ∃ g : Exit (Replies n) → Exit (Coeff n),
      (∀ e ∈ ν.support, Continued r body cap s.pc L P e (g e)) ∧
      Call r body k L cap Z T P s ((ν.map g).map (Exit.after (r.frontTicks+1))) := by
  obtain ⟨g, steps⟩ := Adaptive.select_on ν
    (Continued r body cap s.pc L P) (d.continue_at h)
  refine ⟨g, steps, ?_, ?_, fun small => (large small).elim⟩
  · rw [Request.cost, ite_eq_right large, Request.denseCost]
    exact before (d.next h large steps) h.paid.span.run
      (h.paid.ticks (r.front_charge k L)) h.charged.time
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
    obtain ⟨e, he, rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
    obtain ⟨p, _, _, _, ret, ticks, _⟩ := (steps e he).packet
    change Intervals P r.F s (g e).state (r.frontTicks+1 + (g e).ticks)
    rw [ticks]
    exact ⟨_, _, _, (Nat.add_assoc ..).symm,
      (d.prefixes e he).before h.paid.span.run h.paid.written, ret.paid.span.run, ret.paid.written⟩

/-- Per-invocation assumptions. The sparse side uses the actual cutoff
and permits arbitrary previous words in every location to be allocated. -/
def Needs (r : Request m n) (body : Text) (k : ℕ) (cap : Caps) (Z : Program)
    (T : ℕ → ℕ) (P : Program) (s : State) : Prop :=
  if r.Small then Width r k ∧ Guest.Clean r.stop s.mem
  else Guest.Clean r.F s.mem ∧ Supplies r body cap Z T P s.pc

/-- Strong intermediate result. The sign in the reached memory selects
the continuation. In the dense case the premise is local to that very
state and need not certify any other placement. -/
theorem conditional (h : Routed r body k L P s z) (live : s.halted = false)
    (put : At P s.pc (code body s.pc)) (a : Raw r s.mem)
    (sparseData : 0 < z.mem 210 → Width r k ∧ Guest.Clean r.stop s.mem)
    (denseData : z.mem 210 = 0 → DenseEntry r body P s.pc z →
      ∃ ν, DenseRun r body cap Z T P s.pc z ν) :
    ∃ μ, Call r body k L cap Z T P s μ := by
  by_cases on : 0 < z.mem 210
  · obtain ⟨fit, clean⟩ := sparseData on
    obtain ⟨_, _, result⟩ := sparse_call a fit (h.tested.on.mp on) clean live put h.limit
    exact ⟨_, result cap Z T⟩
  · have large := mt h.tested.on.mpr on
    have entry := h.entry large
    obtain ⟨_, d⟩ := denseData entry.flag entry
    obtain ⟨_, _, complete⟩ := dense_call h large d
    exact ⟨_, complete⟩

/-- Whole placed execution. A dense implementation is required only on
strict excess. The trace through the dispatch is supplied on both sides. -/
theorem whole (a : Raw r s.mem) (live : s.halted = false) (put : At P s.pc (code body s.pc))
    (limit : exitPC body s.pc ≤ L) (need : Needs r body k cap Z T P s) :
    ∃ z μ, Routed r body k L P s z ∧ Call r body k L cap Z T P s μ := by
  obtain ⟨z, h⟩ := route a k live put limit
  have sparseData (on : 0 < z.mem 210) : Width r k ∧ Guest.Clean r.stop s.mem := by
    rwa [Needs, ite_eq_left (h.tested.on.mp on)] at need
  have denseData (_ : z.mem 210 = 0) (entry : DenseEntry r body P s.pc z) :
      ∃ ν, DenseRun r body cap Z T P s.pc z ν := by
    have large : ¬ r.Small := not_le.mpr entry.large
    rw [Needs, ite_eq_right large] at need
    exact need.2 z entry (clean_low h.paid.frame a.layout.high need.1)
  obtain ⟨μ, result⟩ := conditional h live put a sparseData denseData
  exact ⟨z, μ, h, result⟩

#print axioms SparseReturn.call
#print axioms sparse_call
#print axioms DenseRun.next
#print axioms dense_call
#print axioms conditional
#print axioms whole

end CVPRelease.OrientFork

