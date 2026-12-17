import ExactCVP.ReleaseOrientSwitchDense

/-! # Composition, endpoint law and explicit branch charges -/

namespace CVPRelease.OrientSwitch

open LinftySVP.Algorithm (Program State WellFormed run)
open CVP.Parameters (hot)
open Spec (Coeff)
open CVPRelease.Flow (Exit)
open FlagImage (Stage)
open OrientFork (Request Raw Width Caps Replies read polynomial)

variable {m n k L : ℕ} {r : Request m n} {body : Slot} {cap : Caps}
    {P Z : Program} {T : ℕ → ℕ} {s z : State} {μ : PMF (Exit (Coeff n))}

/-- A public allowance using only the cutoff and bit lengths on the
sparse side. The dense side pays for one test, the two-order slot and
one score fold with its transfer. -/
def charge (r : Request m n) (k L : ℕ) (cap : Caps) :=
  if r.Small then (2^(n-hot r.c n)+1)*polynomial m n (r.widths k L)
  else r.frontCost k L + (cap.cost + r.foldCost cap.width cap.top L)

theorem cost_le (r : Request m n) (k L : ℕ) (cap : Caps) :
    r.cost k L cap ≤ charge r k L cap := by
  unfold Request.cost charge
  split
  · exact (r.sparse_cap ‹r.Small› k L).trans
      (Nat.mul_le_mul_left _ (OrientFork.uniform_poly le_rfl))
  · exact le_rfl

/-- The branch witness is attached to the same joint exit measure as
the stage. In the random case every supported slot exit has its own
deterministic continuation with its exact duration. -/
structure Call (r : Request m n) (body : Slot) (k L : ℕ) (cap : Caps) (Z : Program)
    (T : ℕ → ℕ) (P : Program) (s z : State) (μ : PMF (Exit (Coeff n))) : Prop where
  route : Routed r body k L P s z
  stage : Stage P s (r.cost k L cap) (Orient.law r.c r.B r.t r.w r.xs r.ys Z T)
    (Output r body s) μ
  sparse : r.Small → ∃ y, SparseReturn r body k L P s z y ∧
    μ = PMF.pure ⟨r.choice, y, r.sparseTicks⟩
  dense : r.cutoff < r.count → DenseEntry r body P s z ∧
    ∃ ν : PMF (Exit (Replies n)), DenseStage r body cap Z T P s z ν ∧
      ∃ g : Exit (Replies n) → Exit (Coeff n),
        (∀ e ∈ ν.support, Continued r body cap s.pc L P e (g e)) ∧
        μ = (ν.map g).map (Exit.after (r.frontTicks+1))

/-- At a given handoff the dense obligation is just one stage in P
starting at z. On a sparse handoff it is vacuous. -/
theorem conditional (a : Raw r s.mem) (hi : High r) (clean : Guest.Clean r.F s.mem)
    (h : Routed r body k L P s z)
    (fit : r.Small → Width r k)
    (slot : DenseEntry r body P s z → ∃ ν, DenseStage r body cap Z T P s z ν) :
    ∃ μ, Call r body k L cap Z T P s z μ := by
  by_cases on : 0 < z.mem 210
  · have small := h.tested.on.mp on
    obtain ⟨y, ret⟩ := h.search (fit small) on
    have tail : Guest.Clean r.stop s.mem :=
      fun i le => clean i (by unfold Request.stop at le; omega)
    refine ⟨_, h, ?_, fun _ => ⟨y, ret, rfl⟩, fun big => (not_lt.mpr small big).elim⟩
    rw [Request.cost, ite_eq_left small]
    exact ret.stage tail Z T
  · have big := mt h.tested.on.mpr on
    have large := lt_of_not_ge big
    have entry := h.entry hi clean large
    obtain ⟨ν, d⟩ := slot entry
    obtain ⟨g, steps, stage⟩ := dense_call a hi h large d
    refine ⟨_, h, ?_, fun small => (big small).elim, fun _ => ⟨entry, ν, d, g, steps, rfl⟩⟩
    rw [Request.cost, ite_eq_right big]
    exact stage

/-- The guard and physical run equality restrict the obligation to
the unique reached state. There is no condition on the code elsewhere. -/
def Supplies (r : Request m n) (body : Slot) (cap : Caps) (Z : Program) (T : ℕ → ℕ)
    (P : Program) (s : State) : Prop :=
  r.cutoff < r.count → ∀ z, run P (r.frontTicks+1) s = PMF.pure z →
    DenseEntry r body P s z → ∃ ν, DenseStage r body cap Z T P s z ν

theorem whole (a : Raw r s.mem) (hi : High r) (clean : Guest.Clean r.F s.mem)
    (live : s.halted = false)
    (put : Guest.Placed P s.pc (program body s.pc))
    (slot : Supplies r body cap Z T P s) :
    ∃ z μ, Call r body r.inputBits (exitPC body s.pc) cap Z T P s z μ := by
  obtain ⟨z, h⟩ := route a r.inputBits live put le_rfl
  obtain ⟨μ, call⟩ := conditional a hi clean h (fun _ => r.fits)
    (fun entry => slot entry.large z h.paid.span.run entry)
  exact ⟨z, μ, call⟩

theorem Call.uniform (c : Call r body k L cap Z T P s z μ) :
    Stage P s (charge r k L cap) (Orient.law r.c r.B r.t r.w r.xs r.ys Z T)
      (Output r body s) μ := by
  have le := cost_le r k L cap
  exact ⟨c.stage.segment.weaken le, c.stage.law, fun e he =>
    ⟨(c.stage.post e he).1, (c.stage.post e he).2.trans (Nat.add_le_add_left le _)⟩⟩

theorem Call.read_law (c : Call r body k L cap Z T P s z μ) :
    μ.map (fun e => read n e.state.mem) = Orient.law r.c r.B r.t r.w r.xs r.ys Z T := by
  rw [← c.stage.law, PMF.map, PMF.map]
  exact Flow.bind_on fun e he => congrArg PMF.pure (c.stage.post e he).1.resident.read_eq

/-- The dispatch ends in a real advance, so every continuation starts
with a valid space counter even if the caller supplied a stale peak. -/
theorem Call.wellFormed (c : Call r body k L cap Z T P s z μ)
    (e : Exit (Coeff n)) (he : e ∈ μ.support) : WellFormed e.state := by
  by_cases small : r.Small
  · obtain ⟨y, ret, eq⟩ := c.sparse small
    rw [eq, PMF.mem_support_pure_iff] at he
    subst e
    exact Verdict.run_wellFormed P _ c.route.wellFormed
      (by rw [ret.arm.span.run, PMF.mem_support_pure_iff])
  · obtain ⟨_, ν, d, g, steps, eq⟩ := c.dense (lt_of_not_ge small)
    rw [eq] at he
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).mp he
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
    obtain ⟨_, _, _, _, ret, _⟩ := (steps x hx).packet
    have wf := Verdict.run_wellFormed P _ c.route.wellFormed (d.segment.physical x hx)
    change WellFormed (g x).state
    exact Verdict.run_wellFormed P _ wf (by rw [ret.paid.span.run, PMF.mem_support_pure_iff])

theorem Call.resume (c : Call r body k L cap Z T P s z μ) (N : ℕ) (le : r.cost k L cap ≤ N) :
    run P N s = μ.bind (fun e => run P (N-e.ticks) e.state) ∧
    ∀ e ∈ μ.support, e.ticks ≤ r.cost k L cap ∧ e.state ∈ (run P e.ticks s).support ∧
      e.state.time ≤ s.time + r.cost k L cap ∧ WellFormed e.state := by
  refine ⟨c.stage.segment.resume N le, fun e he => ?_⟩
  have path := c.stage.segment.physical e he
  exact ⟨c.stage.segment.bounded e he, path, (c.stage.post e he).2,
    c.wellFormed e he⟩

theorem Call.sparse_budget (c : Call r body k L cap Z T P s z μ) (on : 0 < z.mem 210) :
    r.u*r.v ≤ (z.mem 211).toNat ∧ (z.mem 211).toNat = 2^(n-hot r.c n) ∧
    charge r k L cap = ((z.mem 211).toNat+1)*polynomial m n (r.widths k L) ∧
    ∀ e ∈ μ.support, e.ticks = r.sparseTicks ∧
      e.ticks ≤ ((z.mem 211).toNat+1)*polynomial m n (r.widths k L) ∧
      e.state.time ≤ s.time + ((z.mem 211).toNat+1)*polynomial m n (r.widths k L) := by
  have small := c.route.tested.on.mp on
  obtain ⟨y, ret, eq⟩ := c.sparse small
  obtain ⟨tested, pow, ticks, clock, le⟩ := ret.tested_budget c.route
  refine ⟨tested, pow, by rw [charge, ite_eq_left small, pow], ?_⟩
  intro e he
  rw [eq, PMF.mem_support_pure_iff] at he
  subst e
  exact ⟨rfl, ticks.trans le, clock.trans (Nat.add_le_add_left le _)⟩

/-- There is no product traversal or sparse allocation in this bound. -/
theorem Call.dense_budget (c : Call r body k L cap Z T P s z μ) (off : z.mem 210 = 0) :
    r.cost k L cap = r.frontCost k L + (cap.cost + r.foldCost cap.width cap.top L) ∧
    ∀ u ∈ μ.support, ∃ (e : Exit (Replies n)) (p : OrientFork.Packet n),
      e.state.pc = foldPC body s.pc ∧ e.ticks ≤ cap.cost ∧
      e.state.time ≤ z.time + cap.cost ∧ e.state ∈ (run P e.ticks z).support ∧
      p.values = e.value ∧ p.top ≤ cap.top ∧ OrientFork.Delivered r cap.width p e.state.mem ∧
      Returned r body s.pc cap.width L p P e.state u.state ∧
      u.ticks = r.frontTicks+1+(e.ticks+(p.ticks m+2)) ∧
      u.state.time ≤ e.state.time + r.foldCost cap.width cap.top L ∧
      u.value = r.combine e.value := by
  have big := mt c.route.tested.on.mpr (show ¬0 < z.mem 210 by rw [off]; exact lt_irrefl _)
  obtain ⟨_, ν, d, g, cont, eq⟩ := c.dense (lt_of_not_ge big)
  refine ⟨ite_eq_right big, ?_⟩
  intro u hu
  rw [eq] at hu
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
  obtain ⟨e, he, rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
  obtain ⟨p, val, le, delivered, ret, ticks, ans⟩ := (cont e he).packet
  exact ⟨e, p, (d.post e he).1.site, d.segment.bounded e he, (d.post e he).2,
    d.segment.physical e he, val, le, delivered, ret, congrArg (r.frontTicks+1+·) ticks,
    (ret.paid.charge (OrientFork.fold_charge r cap.width L le)).time, ans⟩

#print axioms charge
#print axioms cost_le
#print axioms conditional
#print axioms whole
#print axioms Call.uniform
#print axioms Call.read_law
#print axioms Call.wellFormed
#print axioms Call.resume
#print axioms Call.sparse_budget
#print axioms Call.dense_budget

end CVPRelease.OrientSwitch
