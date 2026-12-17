import ExactCVP.ReleaseOrientForkFrames

/-! # The sole open code slot and the common exit convention -/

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

/-- First the original target on the left, then on the right with the
two lists reversed. Both runs use the same bit lift, solver and timeout.
The second run is made even when the first one succeeds. -/
noncomputable def Request.orders (r : Request m n) (Z : Program) (T : ℕ → ℕ) : PMF (Replies n) :=
  (DenseCoeff.law r.c r.B r.t r.t 0 (ActualTags.bitLift r.w) r.xs r.ys Z T).bind fun a =>
    (DenseCoeff.law r.c r.B r.t 0 r.t (ActualTags.bitLift r.w) r.ys r.xs Z T).map fun b => (a,b)

theorem Request.sparse_law (small : r.Small) (Z : Program) (T : ℕ → ℕ) :
    r.law Z T = PMF.pure r.choice :=
  Orient.program_sparse r.B r.t r.c r.w _ _ (r.scaled.mp small)

theorem Request.dense_law (large : ¬ r.Small) (Z : Program) (T : ℕ → ℕ) :
    r.law Z T = (r.orders Z T).map r.combine := by
  rw [Request.law, Orient.law, Orient.program_dense r.B r.t r.c r.w _ _
    (lt_of_not_ge (mt r.scaled.mpr large)), Request.orders, PMF.map_bind]
  simp only [PMF.map_comp]
  rfl

theorem Routed.law (h : Routed r body k L P s z) (Z : Program) (T : ℕ → ℕ) :
    r.law Z T = if 0 < z.mem 210 then PMF.pure r.choice else (r.orders Z T).map r.combine := by
  split
  · rename_i on
    exact Request.sparse_law (h.tested.on.mp on) Z T
  · rename_i off
    exact Request.dense_law (mt h.tested.on.mpr off) Z T

/-- Caps supplied by the future implementation. The first is a budget
for both actual elapsed instructions and the physical RAM clock. -/
structure Caps where
  cost : ℕ
  width : ℕ
  top : ℕ

variable {cap : Caps}

/-- There is no product bound on a dense invocation. The slot sees the
same raw descriptor and arrays, and the actual decision and its witnesses. -/
structure DenseEntry (r : Request m n) (body : Text) (P : Program) (pc : ℕ) (z : State) : Prop where
  raw : Raw r z.mem
  live : z.halted = false
  site : z.pc = densePC pc
  placed : At P z.pc (fragment ctl (lowered body) z.pc)
  large : r.cutoff < r.count
  flag : z.mem 210 = 0
  power : z.mem 211 = (r.cutoff : ℤ)
  meter : z.mem 212 = (Meter.limit r.c n : ℤ)
  excess : z.mem 27 = (r.count : ℤ) - r.cutoff

theorem Routed.entry (h : Routed r body k L P s z) (large : ¬ r.Small) :
    DenseEntry r body P s.pc z := by
  obtain ⟨site, _, zero, big, _, _, put⟩ := h.dense_entry large
  obtain ⟨_, power, meter, excess⟩ := h.tested.decision
  exact ⟨h.tested.raw, h.paid.live, site, put, big, zero, power, meter, excess⟩

/-- The law of the supplied slot concerns two optional answers, not the
winner. Its live return falls through to the caller's comparison code. -/
structure RepliesAt (r : Request m n) (body : Text) (cap : Caps) (pc : ℕ)
    (v : Replies n) (y : State) : Prop where
  live : y.halted = false
  site : y.pc = foldPC body pc
  data : ∃ p : Packet n, p.values = v ∧ p.top ≤ cap.top ∧ Delivered r cap.width p y.mem

/-- A genuine charged segment of this same host with universal prefix frames.
Durations, pointer allocation and old scratch can vary over the support. -/
structure DenseRun (r : Request m n) (body : Text) (cap : Caps) (Z : Program) (T : ℕ → ℕ)
    (P : Program) (pc : ℕ) (z : State) (ν : PMF (Exit (Replies n))) : Prop where
  stage : Stage P z cap.cost (r.orders Z T) (RepliesAt r body cap pc) ν
  prefixes : ∀ e ∈ ν.support, Framed P r.F z e.state e.ticks

theorem DenseRun.frames {ν : PMF (Exit (Replies n))}
    (h : DenseRun r body cap Z T P pc z ν) (e : Exit (Replies n)) (he : e ∈ ν.support) :
    History P r.F z e.state e.ticks := (h.prefixes e he).history

/-- A reusable contract for the single Text parameter. The caller will
supply the original first free word with its clean suffix. -/
def Supplies (r : Request m n) (body : Text) (cap : Caps) (Z : Program) (T : ℕ → ℕ)
    (P : Program) (pc : ℕ) : Prop :=
  ∀ z, DenseEntry r body P pc z → Guest.Clean r.F z.mem →
    ∃ ν, DenseRun r body cap Z T P pc z ν

def Request.denseCost (r : Request m n) (k L : ℕ) (cap : Caps) :=
  r.frontCost k L + (cap.cost + r.foldCost cap.width cap.top L)

/-- The sparse charge is independent of all three dense allowances. -/
def Request.cost (r : Request m n) (k L : ℕ) (cap : Caps) :=
  if r.Small then r.sparseCost k L else r.denseCost k L cap

/-- Identical physical return convention on every supported exit. The
branch-specific facts retain the first minimum and the optional winner. -/
structure Output (r : Request m n) (body : Text) (s : State) (a : Coeff n) (y : State) : Prop where
  live : y.halted = false
  pc : y.pc = exitPC body s.pc
  kept : Keep r.F s.mem y.mem
  raw : Raw r y.mem
  resident : Resident r.F a y.mem
  sparse : r.Small → a = r.choice ∧ Searched r y.mem ∧ SameOutside (writes r) s.mem y.mem
  dense : ¬ r.Small → ∃ p, Folded r p y.mem ∧ a = r.combine p.values

/-- Joint exit measure of this host, with the exact marginal and a chain
of physical steps for every supported duration. -/
structure Call (r : Request m n) (body : Text) (k L : ℕ) (cap : Caps) (Z : Program)
    (T : ℕ → ℕ) (P : Program) (s : State) (μ : PMF (Exit (Coeff n))) : Prop where
  stage : Stage P s (r.cost k L cap) (r.law Z T) (Output r body s) μ
  intervals : ∀ e ∈ μ.support, Intervals P r.F s e.state e.ticks
  exactSparse : r.Small → ∀ e ∈ μ.support,
    e.ticks = r.sparseTicks ∧ SparseReturn r body k L P s e.state

variable {μ : PMF (Exit (Coeff n))}

theorem Call.frames (c : Call r body k L cap Z T P s μ) (e : Exit (Coeff n)) (he : e ∈ μ.support) :
    History P r.F s e.state e.ticks := (c.intervals _ he).history

/-- Recover the distribution solely by dereferencing register 217. -/
theorem Call.read_law (c : Call r body k L cap Z T P s μ) :
    μ.map (fun e => read n e.state.mem) = Orient.law r.c r.B r.t r.w r.xs r.ys Z T := by
  change _ = r.law Z T
  rw [← c.stage.law, PMF.map, PMF.map]
  exact Flow.bind_on fun e he => congrArg PMF.pure (c.stage.post e he).1.resident.read_eq

theorem Call.at_prefix (c : Call r body k L cap Z T P s μ) (a : Raw r s.mem)
    {e : Exit (Coeff n)} (he : e ∈ μ.support) {j : ℕ} (le : j ≤ e.ticks) :
    ∃ x, x ∈ (run P j s).support ∧ e.state ∈ (run P (e.ticks-j) x).support ∧
      Raw r x.mem ∧ Keep r.F s.mem x.mem := by
  obtain ⟨x, first, last⟩ := (c.frames e he).split le
  exact ⟨x, first.supported, last.supported, a.keep first.keep, first.keep⟩

theorem Call.prefix_frame (c : Call r body k L cap Z T P s μ) (a : Raw r s.mem)
    (small : r.Small) {j : ℕ} (le : j ≤ r.sparseTicks) (hy : y ∈ (run P j s).support) :
    SameOutside (writes r) s.mem y.mem ∧ Keep r.F s.mem y.mem ∧ Raw r y.mem ∧
    ∀ i ≥ r.stop, y.mem i = s.mem i := by
  obtain ⟨e, he⟩ := μ.support_nonempty
  exact (c.exactSparse small e he).2.at_prefix a le hy

#print axioms Request.sparse_law
#print axioms Request.dense_law
#print axioms Routed.law
#print axioms Call.read_law
#print axioms Call.at_prefix
#print axioms Call.prefix_frame

end CVPRelease.OrientFork

