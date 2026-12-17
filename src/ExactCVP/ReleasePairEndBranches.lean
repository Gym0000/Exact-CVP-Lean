import ExactCVP.ReleasePairEndStage

/-! # The dispatch and the actual chronological winner -/
namespace CVPRelease.PairEnd

open LinftySVP.Algorithm (Memory State Program run run_add)
open OrientFork (Request Packet Replies read)
open CVPRelease.Flow (Exit)
open CVP.Parameters (Fits hot)
open Spec (Coeff)

variable {m n : ℕ} {r : Request m n} {P Z : Program} {s a b d : State}
    {T : ℕ → ℕ} {K : ℕ} {ρ δ : ℝ} {μ ν : PMF (Exit (Coeff n))}

/-- The exact route used in the proof of the search theorem, including
the address bound and the caps of the linked two-order image. -/
abbrev Route (P Z : Program) (T : ℕ → ℕ) (K : ℕ) (r : Request m n) (b d : State) :=
  OrientSwitch.Call (nested r) (OrientLink.slot Z) r.inputBits
    (OrientSwitch.exitPC (OrientLink.slot Z) b.pc)
    (OrientLink.bound (nested r) P Z K (OrientSwitch.densePC b.pc)) Z T P b d

structure Detailed (P Z : Program) (T : ℕ → ℕ) (K : ℕ) (r : Request m n)
    (s : State) (μ : PMF (Exit (Coeff n))) : Prop extends Execution P Z T K r s μ where
  dispatch : ∃ a b d ν, ∃ g : Exit (Coeff n) → Exit (Coeff n), Start P Z r s a b ∧
    Route P Z T K r b d ν ∧ (∀ y ∈ ν.support, Closed P Z r s y (g y)) ∧
    μ = (ν.map g).map (Exit.after 18)

/-- Retain the dispatch evidence on the same measure that realizes the
public search contract. No strengthening of the callee frame is needed. -/
theorem of_route (e : Entry r s.mem) (pre : Start P Z r s a b)
    (call : Route P Z T K r b d ν) (above : ∀ y ∈ ν.support, 265 ≤ (y.state.mem 217).toNat) :
    ∃ μ, Detailed P Z T K r s μ := by
  have stage := call.uniform
  have inner : Inner P Z T K r b ν := by
    refine ⟨stage.segment, stage.law, ?_⟩
    intro y hy
    obtain ⟨out,time⟩ := stage.post y hy
    obtain ⟨_,_,_,ge,room,row,fresh⟩ := out.resident.endpoints
    have mem : y.value ∈ (r.law Z T).support := by
      change y.value ∈ (Orient.law (nested r).c (nested r).B (nested r).t
        (nested r).w (nested r).xs (nested r).ys Z T).support
      rw [← stage.law]
      exact (PMF.mem_support_map_iff ..).mpr ⟨y,hy,rfl⟩
    have loc := out.pc.trans (OrientSwitch.exit_eq ..)
    rw [← OrientLink.program, OrientLink.length] at loc
    refine ⟨⟨loc, out.live, call.wellFormed y hy, out.kept, out.raw, above y hy,
      ge, OrientLink.cursor call y hy, room, row, ?_, fresh⟩, time⟩
    unfold Request.law at mem
    exact OrientWidth.law_bits (Nat.succ_pos _)
      (fun _ h i => Nat.le_succ_of_le (r.fits.left _ h i))
      (fun _ h i => Nat.le_succ_of_le (r.fits.right _ h i)) mem
  obtain ⟨g,close,h⟩ := attach e pre inner
  exact ⟨_,h,a,b,d,ν,g,pre,call,close,rfl⟩

theorem detailed (fit : Fits r.c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (e : Entry r s.mem) (live : s.halted = false)
    (here : Guest.Placed P s.pc (program s.pc r.c Z)) :
    ∃ μ, Detailed P Z T K r s μ := by
  obtain ⟨a,b,pre⟩ := start e (lt_of_lt_of_le (by decide) fit.qmin) live here
  obtain ⟨d,ν,call,above⟩ := OrientLink.routed (r := nested r) fit calls rate pre.raw pre.high
    pre.clean pre.save.path.live pre.here
  exact of_route e pre call above

/-- At or below the cutoff the dense program is never entered, even for
a guest with no correctness or time certificate. -/
theorem small_only (T : ℕ → ℕ) (K : ℕ) (pos : 0 < r.c.q) (small : r.Small)
    (e : Entry r s.mem) (live : s.halted = false)
    (here : Guest.Placed P s.pc (program s.pc r.c Z)) :
    ∃ μ, Detailed P Z T K r s μ := by
  obtain ⟨a,b,pre⟩ := start e pos live here
  have supply : OrientSwitch.Supplies (nested r) (OrientLink.slot Z)
      (OrientLink.bound (nested r) P Z K (OrientSwitch.densePC b.pc)) Z T P b :=
    fun large => (not_lt.mpr small large).elim
  obtain ⟨d,ν,call⟩ := OrientSwitch.whole pre.raw pre.high pre.clean pre.save.path.live pre.here supply
  refine of_route e pre call ?_
  intro y hy
  obtain ⟨v,out,eq⟩ := call.sparse small
  rw [eq,PMF.mem_support_pure_iff] at hy
  subst y
  change 265 ≤ (v.mem 217).toNat
  rw [out.result.ptrs.answer, Int.toNat_natCast]
  exact ((pre.high.free pre.raw).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)

/-- The selected occurrence, including the first-index tie rule in the
original squared distance. Zero is returned only as a fallback when the
product is empty, or as an ordinary candidate. -/
def First (r : Request m n) (u : Memory) : Prop :=
  let rows := Orient.pairSums (ActualTags.bitLift r.w) r.xs r.ys
  u 215 = (r.count : ℤ) ∧
  ((r.count = 0 ∧ read n u = 0 ∧ u 33 = 0 ∧ u 220 = 0) ∨
    (0 < r.count ∧ ∃ i : ℕ, u 33 = (i : ℤ) ∧ rows[i]? = some (read n u) ∧
      u 220 = CVPBase.Distance.key r.B r.t (read n u) ∧
      ∀ j x, rows[j]? = some x →
        CVPBase.Distance.squared r.B r.t (read n u) ≤ CVPBase.Distance.squared r.B r.t x ∧
        (CVPBase.Distance.squared r.B r.t (read n u) =
          CVPBase.Distance.squared r.B r.t x → i ≤ j)))

theorem Detailed.sparse (h : Detailed P Z T K r s μ) (small : r.Small) :
    ∃ z, μ = PMF.pure ⟨r.choice,z,18+(r.sparseTicks+5)⟩ ∧
      run P (18+(r.sparseTicks+5)) s = PMF.pure z ∧ Return r Z s r.choice z ∧
      z.mem 217 = ((r.F+1+r.count*n+r.count : ℕ) : ℤ) ∧
      z.mem 225 = ((r.F+1+r.count*n+r.count+n : ℕ) : ℤ) ∧ First r z.mem := by
  obtain ⟨a,b,d,ν,g,pre,route,close,eq⟩ := h.dispatch
  obtain ⟨y,out,pure⟩ := route.sparse small
  let e : Exit (Coeff n) := ⟨r.choice,y,r.sparseTicks⟩
  have one : ν = PMF.pure e := pure
  have c := close e (by rw [one, PMF.mem_support_pure_iff])
  have val : (g e).value = r.choice := c.value
  have ticks : (g e).ticks = r.sparseTicks+5 := c.ticks
  have res : Return r Z s r.choice (g e).state := val ▸ c.post
  have frame := c.pop.path.frame
  refine ⟨(g e).state, ?_, ?_, res, (frame 217 (by decide)).trans out.result.ptrs.answer,
    (frame 225 (by decide)).trans out.result.ptrs.tail, ?_⟩
  · rw [eq, one, PMF.pure_map, PMF.pure_map, Exit.after, ticks, val]
  · rw [run_add, pre.run_eq, PMF.pure_bind, run_add]
    have path : run P r.sparseTicks b = PMF.pure y := out.paid.span.run
    rw [path, PMF.pure_bind]
    exact c.pop.path.run_eq
  · have row : read n (g e).state.mem = read n e.state.mem :=
      res.read_eq.trans out.result.read_eq.symm
    unfold First
    rw [row, frame 215 (by decide), frame 33 (by decide), frame 220 (by decide)]
    exact out.result.cases

/-- A packet records the actual slot exit, not an independent sample from
the marginal. The final choice uses the original scoring instance. -/
structure Selection (r : Request m n) (P Z : Program) (K : ℕ) (s : State)
    (v : Exit (Replies n)) (z : Exit (Coeff n)) (p : Packet n) : Prop where
  stored : OrientFork.Delivered (nested r)
    (OrientLink.bound (nested r) P Z K (OrientSwitch.densePC (s.pc+18))).width p v.state.mem
  kept : ∀ i, 258 ≤ i → z.state.mem i = v.state.mem i
  pair : p.values = v.value
  top : p.top ≤ OrderPair.cap (OrientLink.data (nested r)) (OrientLink.width (nested r))
  ticks : z.ticks = 18 + (r.frontTicks+1+(v.ticks+(p.ticks m+2))+5)
  tag : z.state.mem 216 = ScoreFold.flag (p.selected r)
  ptr : z.state.mem 217 = (p.pointer r : ℤ)
  cursor : z.state.mem 225 = ((p.top+n : ℕ) : ℤ)
  value : z.value = r.combine v.value
  post : Return r Z s z.value z.state

theorem Detailed.dense (h : Detailed P Z T K r s μ) (large : r.cutoff < r.count) :
    ∃ d, ∃ ν : PMF (Exit (Replies n)), ∃ f : Exit (Replies n) → Exit (Coeff n),
      run P (18+(r.frontTicks+1)) s = PMF.pure d ∧ d.pc = OrientSwitch.densePC (s.pc+18) ∧
      Flow.Segment P d (OrientLink.bound (nested r) P Z K d.pc).cost ν ∧
      ν.map Exit.value = r.orders Z T ∧ μ = ν.map f ∧
      ∀ v ∈ ν.support, ∃ p, Selection r P Z K s v (f v) p := by
  obtain ⟨a,b,d,η,g,pre,route,close,eq⟩ := h.dispatch
  obtain ⟨entry,ν,slot,f,follow,joint⟩ := route.dense large
  let go := fun v => Exit.after 18 (g (Exit.after (r.frontTicks+1) (f v)))
  refine ⟨d,ν,go,?_,?_,?_,slot.law,?_,?_⟩
  · rw [run_add, pre.run_eq, PMF.pure_bind]
    exact route.route.paid.span.run
  · rw [← pre.next]
    exact entry.site
  · rw [entry.site]
    exact slot.segment
  · rw [eq, joint, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    rfl
  intro v hv
  obtain ⟨p,pair,top,stored,ret,ticks,val⟩ := (follow v hv).packet
  have mem : Exit.after (r.frontTicks+1) (f v) ∈ η.support := by
    rw [joint]
    exact (PMF.mem_support_map_iff ..).mpr ⟨_, (PMF.mem_support_map_iff ..).mpr ⟨v,hv,rfl⟩,rfl⟩
  have c := close _ mem
  have frame := c.pop.path.frame
  refine ⟨p, ?_, ?_, pair, top, ?_, (frame 216 (by decide)).trans ret.out.tag,
    (frame 217 (by decide)).trans ret.out.ptr, (frame 225 (by decide)).trans ret.out.tail,
    c.value.trans val, c.post⟩
  · rw [← pre.next]; exact stored
  · intro i hi
    exact (frame i (by rw [mem_cells]; omega)).trans
      (ret.paid.frame i (by rw [OrientFork.mem_low]; omega))
  · exact congrArg (18+·) (c.ticks.trans (congrArg (fun k => r.frontTicks+1+k+5) ticks))

#print axioms of_route
#print axioms detailed
#print axioms small_only
#print axioms Detailed.sparse
#print axioms Detailed.dense
end CVPRelease.PairEnd
