import ExactCVP.ReleaseBatchChargeRows

/-!
# One physical iteration at the fixed decoder site

The coupled exit retains the actual state after the conditional transfer.
The decode, reload, row store, and transfer below have shared endpoints.
-/

namespace CVPRelease.BatchCharge

open LinftySVP.Algorithm (Program State EveryExecution run)
open LinftySVP.Algorithm.Structured (SameOutside testState At)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open CVPRelease.Flow (Exit Segment)
open SVPBoost (Reply)
open ShotStore (replyWidth)
open ShortBits (cap)

variable {H S : Program} {site f p out d r b k j dest : ℕ} {bs : List Bool}
  {s t : State} {y : Exit (Reply r)}

/-- A shot followed by its actual test, including a final test with j = 0.
The entry counter includes the current row. The branch uses the remaining
value after the subtraction in the store. -/
structure Iteration (H S : Program) (site f p out d r b : ℕ) (bs : List Bool)
    (j dest : ℕ) (s : State) (y : Exit (Reply r)) : Prop extends wrote : Dyn.Wrote s y where
  here : s.pc = site
  before : s.mem 125 = ((j+1 : ℕ) : ℤ)
  location : s.mem 126 = (dest : ℤ)
  remaining : y.state.mem 125 = (j : ℤ)
  next : y.state.pc = Dyn.head site (Dyn.stop site S) j
  reached : y.state ∈ (run H y.ticks s).support
  trace : ∃ ν, Decode.Run H S f p out d r s bs b ν ∧
    ∃ e ∈ ν.support, ∃ u v : State,
      y.value = (Decode.readExit r d e).value ∧
      y.ticks = e.ticks + (1 + ShotStore.ticks r) + 1 ∧
      ShotStore.Saved H f p out d dest (j+1) bs s (Decode.readExit r d e) u v ∧
      H[v.pc]? = some (.jmpPos 125 site) ∧
      Clear.Path H v y.state 1 (Dyn.jumpPrice site j) ∅

theorem Iteration.time (h : Iteration H S site f p out d r b bs j dest s y) :
    y.state.time ≤ s.time + turnPrice f p site S.length bs.length b j y.value := by
  obtain ⟨_, call, e, he, _, v, value, _, saved, _, jump⟩ := h.trace
  have pre := (call.valid e he).elapsed
  have post : v.time ≤ e.state.time +
      ShotStore.tailPrice f e.state.pc (j+1) (replyWidth (cap bs.length) y.value) r := by
    rw [value]
    exact saved.move.time
  rw [(call.valid e he).next, h.here] at post
  rw [h.here] at pre
  rw [jump.time, turnPrice_eq]
  unfold ShotStore.tailPrice at post
  omega

/-- The actual store PC follows the one-instruction reload. The same
memories witness the structured runs, the two write prefixes, the frames
and the real machine price. Rejection writes zeros without a source load. -/
theorem Iteration.store (h : Iteration H S site f p out d r b bs j dest s y) :
    let w := replyWidth (cap bs.length) y.value
    let E := ShotStore.writes dest r
    ∃ e u v : State, ∃ a : ℕ,
      e ∈ (run H a s).support ∧ y.ticks = a + (1 + ShotStore.ticks r) + 1 ∧
      Runs (Parse.window f 0) SVPBoost.reloadText e.mem 1 {228} (fun m => m = u.mem) ∧
      PrefixIn SVPBoost.reloadText e.mem 1 {228} ∧ SameOutside {228} e.mem u.mem ∧
      run H 1 e = PMF.pure u ∧ u.pc = site + (115 + 16*S.length) + 1 ∧
      At H u.pc (ShotStore.code u.pc) ∧
      Runs (ShotStore.window f (j+1) w) ShotStore.text u.mem (ShotStore.ticks r) E
        (fun m => m = v.mem) ∧
      PrefixIn ShotStore.text u.mem (ShotStore.ticks r) E ∧ SameOutside E u.mem v.mem ∧
      run H (ShotStore.ticks r) u = PMF.pure v ∧
      v.time ≤ u.time + ShotStore.price f u.pc (j+1) w r ∧
      ShotStore.Stored d dest (j+1) y.value v.mem ∧
      (y.value = none → ShotStore.NoLoad H u (ShotStore.ticks r)) ∧
      H[v.pc]? = some (.jmpPos 125 site) ∧ Clear.Path H v y.state 1 (Dyn.jumpPrice site j) ∅ := by
  obtain ⟨_, call, e, he, u, v, value, ticks, saved, fetch, jump⟩ := h.trace
  simp only [value]
  have here : u.pc = e.state.pc + 1 := saved.reload.pc
  rw [(call.valid e he).next, h.here] at here
  exact ⟨e.state, u, v, e.ticks, call.physical.physical _ he, ticks, saved.reload.runs,
    saved.reload.pre, saved.reload.frame, saved.reload.span.run, here, saved.store.placed,
    saved.store.path.runs rfl, saved.store.pre, saved.store.frame, saved.store.move.law,
    saved.store.move.time, saved.store.result, saved.store.no_load, fetch, jump⟩

/-- Refine the bound on the conditional transfer to its exact tick and
time. Neither arm can stay at the transfer instruction. -/
theorem branch_exact {μ : PMF (Exit (Reply r))} {v : Exit (Reply r)} {fee : Adaptive.Charge}
    (pl : Guest.Placed H site (Dyn.body site S))
    (shot : ShotStore.Shot H S f p out d dest (j+1) r b s bs μ)
    (start : s.pc = site) (hv : v ∈ μ.support)
    (move : Adaptive.Move H ∅ ⟨1, Dyn.jumpPrice site k⟩ v.state t fee)
    (next : Dyn.Cursor site (Dyn.stop site S) f p out d r k bs j t) :
    fee.ticks = 1 ∧ H[v.state.pc]? = some (.jmpPos 125 site) ∧
      Clear.Path H v.state t 1 (Dyn.jumpPrice site j) ∅ := by
  obtain ⟨ready, atPC, _, counter, _⟩ := shot.result hv
  rw [start] at atPC
  rw [Nat.add_sub_cancel] at counter
  have fetch : H[v.state.pc]? = some (.jmpPos 125 site) := by
    rw [atPC]
    exact (Compile.placed_right (show Guest.Placed H site
      (ShotStore.shotCode S site ++ [.jmpPos 125 site]) from pl)) 0 (by simp)
  have one : fee.ticks = 1 := by
    have le : fee.ticks ≤ 1 := move.bound.1
    by_contra ne
    have eq := move.path.run_eq
    rw [show fee.ticks = 0 by omega] at eq
    have same : t = v.state := (PMF.mem_support_pure_iff ..).mp
      (show t ∈ (run H 0 v.state).support by rw [eq, PMF.mem_support_pure_iff])
    have addr := next.here
    rw [same, atPC, ShotStore.shot_length, Dyn.head, Dyn.stop] at addr
    split at addr <;> omega
  have actual : Clear.Path H v.state (testState 125 site v.state) 1 (Dyn.jumpPrice site j) ∅ :=
    Clear.Path.jump ready.live fetch counter
  have same : t = testState 125 site v.state := (PMF.mem_support_pure_iff ..).mp
    (by rw [← actual.run_eq, ← one, move.path.run_eq, PMF.mem_support_pure_iff])
  exact ⟨one, fetch, same.symm ▸ actual⟩

/-- Bind the real branch to the placed shot. The observation is the
optional decoded value, including the distinction between none and zero. -/
theorem one_turn (pl : Guest.Placed H site (Dyn.body site S))
    (bounded : EveryExecution S bs (b+1) b b (fun _ => True))
    (atStart : Dyn.Cursor site (Dyn.stop site S) f p out d r k bs (j+1) s) :
    ∃ μ : PMF (Exit (Reply r)), Segment H s (ShotStore.shotTicks r bs.length b + 1) μ ∧
      μ.map Exit.value = Decode.kernel S bs b r ∧
      ∀ y ∈ μ.support, Dyn.Cursor site (Dyn.stop site S) f p out d r k bs j y.state ∧
        Iteration H S site f p out d r b bs j (s.mem 126).toNat s y := by
  have start := atStart.here.trans (ite_eq_right (Nat.succ_ne_zero j))
  obtain ⟨base, ptr, high, room⟩ := atStart.space
  have first : base+r ≤ p := by rw [Nat.succ_mul] at room; omega
  have place : Guest.Placed H s.pc (ShotStore.shotCode S s.pc) := by
    rw [start]
    exact Compile.placed_left (show Guest.Placed H site
      (ShotStore.shotCode S site ++ [.jmpPos 125 site]) from pl)
  obtain ⟨μ, shot⟩ := ShotStore.shot atStart.start high first atStart.count ptr
    (Nat.succ_pos _) place bounded
  let post (v : Exit (Reply r)) (t : State) (fee : Adaptive.Charge) :=
    Dyn.Cursor site (Dyn.stop site S) f p out d r k bs j t ∧
      Dyn.Wrote s ⟨v.value, t, v.ticks + fee.ticks⟩
  obtain ⟨ν, run, law, valid⟩ := Flow.postprocess shot.physical id post
    (cap := ⟨1, Dyn.jumpPrice site k⟩) (E := ∅)
    (fun _ hv => Dyn.branch pl shot start atStart.enough high room ptr hv)
  rw [PMF.map_id, shot.law] at law
  refine ⟨ν, run, law, ?_⟩
  intro y hy
  obtain ⟨v, hv, fee, action, ⟨next, wrote⟩, ticks, value⟩ := valid y hy
  obtain ⟨one, fetch, jump⟩ := branch_exact pl shot start hv action next
  obtain ⟨η, call, trace⟩ := shot.trace
  obtain ⟨e, he, u, _, reply, elapsed, saved⟩ := trace v hv
  rw [ptr, Int.toNat_natCast]
  exact ⟨next, ⟨wrote.ptr, by rw [value]; exact wrote.cells, wrote.prior⟩,
    start, atStart.count, ptr, next.count, next.here, run.physical _ hy,
    η, call, e, he, u, v.state, value.trans reply, by rw [ticks, elapsed, one],
    saved, fetch, jump⟩

#print axioms Iteration
#print axioms Iteration.time
#print axioms Iteration.store
#print axioms branch_exact
#print axioms one_turn

end CVPRelease.BatchCharge
