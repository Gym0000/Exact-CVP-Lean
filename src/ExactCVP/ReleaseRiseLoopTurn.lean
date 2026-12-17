import ExactCVP.ReleaseRiseLoopPaid

/-! # One emission on the live state, including the jump back to the reader -/
namespace CVPRelease.RiseLoop

open LinftySVP.Algorithm (Program State run run_add)
open SpineLaw (Table terminal Width)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)

variable {m n j k unit : ℕ} {P body : Program} {x : Input m n} {entry s u z : State}
  {xs : Table} {e : Exit Table} {hj : j+1 < x.frames.length}

/-- A witness of the actual visit, slot outcome, and paid back edge.
The postcondition of the slot is required at e.state alone. -/
structure Turn (x : Input m n) (P body : Program) (entry : State) (unit j : ℕ)
    (hj : j+1 < x.frames.length) (xs : Table) (s u : State) (e : Exit Table) (z : State) : Prop where
  scan : Scan x P entry.pc (j+1) hj s u
  request : Request x P entry unit j hj xs u
  emission : ∃ μ, Stage P u unit (x.emit j hj xs) (Returned body entry.pc u) μ ∧ e ∈ μ.support
  again : Jump P 164 (header entry.pc) (cursorBits x unit) e.state z
  location : z.pc = header entry.pc

theorem Turn.returned (a : Turn x P body entry unit j hj xs s u e z) :
    Returned body entry.pc u e.value e.state := by
  obtain ⟨_,g,he⟩ := a.emission
  exact (g.post e he).1

theorem Turn.support (a : Turn x P body entry unit j hj xs s u e z) :
    e.value ∈ (x.emit j hj xs).support := by
  obtain ⟨_,g,he⟩ := a.emission
  rw [← g.law]
  exact (PMF.mem_support_map_iff ..).mpr ⟨_,he,rfl⟩

theorem Turn.head (a : Turn x P body entry unit j hj xs s u e z) (h : Start x entry) :
    Head x entry unit j (Nat.lt_of_succ_lt hj) e.value z := by
  obtain ⟨_,g,he⟩ := a.emission
  have r := a.returned
  have b := a.request.bank
  have w : Width x.frames[j+1].cols e.value := SpineLaw.kernel_width a.support
  rw [a.request.parent.follows.cols] at w
  refine ⟨a.location,a.again.live,?_,?_,w,?_⟩
  · rw [a.again.same]
    exact r.ready b h a.request.current.ready
  · rw [a.again.same]
    exact r.bank b (g.segment.physical e he) (g.post e he).2
  · rw [x.dist_step hj,PMF.mem_support_bind_iff]
    exact ⟨xs,a.request.member,a.support⟩

/-- A prefix of the actual trajectory. The count at the next header is
j+1. Each constructor after boot consumes exactly one slot outcome. -/
inductive Trail (x : Input m n) (P body : Program) (entry : State) (unit : ℕ) :
    (j : ℕ) → j < x.frames.length → Table → State → ℕ → Prop where
  | first {j : ℕ} {hj : j < x.frames.length} {s : State} (last : j+1 = x.frames.length)
      (boot : Booted x P entry s) : Trail x P body entry unit j hj terminal s 4
  | step {j : ℕ} {hj : j+1 < x.frames.length} {xs : Table} {s u z : State} {e : Exit Table}
      {k : ℕ} (prev : Trail x P body entry unit (j+1) hj xs s k)
      (turn : Turn x P body entry unit j hj xs s u e z) :
      Trail x P body entry unit j (Nat.lt_of_succ_lt hj) e.value z
        (k + (scanTicks x (j+1) + (e.ticks+1)))

theorem Trail.head {hi : j < x.frames.length} (a : Trail x P body entry unit j hi xs s k)
    (h : Start x entry) : Head x entry unit j hi xs s := by
  cases a with
  | first last b => exact b.head h _ _ last
  | step _ t => exact t.head h

theorem Turn.physical (a : Turn x P body entry unit j hj xs s u e z) :
    z ∈ (run P (scanTicks x (j+1) + (e.ticks+1)) s).support := by
  obtain ⟨_,g,he⟩ := a.emission
  rw [run_add,a.scan.go,PMF.pure_bind,run_add,PMF.mem_support_bind_iff]
  exact ⟨_,g.segment.physical e he,by rw [a.again.go,PMF.mem_support_pure_iff]⟩

theorem Trail.physical {hi : j < x.frames.length}
    (a : Trail x P body entry unit j hi xs s k) : s ∈ (run P k entry).support := by
  induction a with
  | first _ b => rw [b.path.run_eq,PMF.mem_support_pure_iff]
  | step _ turn ih =>
    rw [run_add,PMF.mem_support_bind_iff]
    exact ⟨_,ih,turn.physical⟩

/-- Execute a single step at the fixed address. All continuation choices
are made on the support of the one installed call. -/
theorem turn (h : Start x entry) (place : Sites P body entry.pc)
    (single : Single x P body entry unit)
    (prev : Trail x P body entry unit (j+1) hj xs s k) :
    ∃ μ, Paid P s (turnCost x unit entry.pc) (x.emit j hj xs)
      (fun ys z i => Trail x P body entry unit j (Nat.lt_of_succ_lt hj) ys z (k+i)) μ := by
  have ready := prev.head h
  obtain ⟨u,a⟩ := scan h place ready
  have req := request h ready prev.physical a
  obtain ⟨μ,st⟩ := single j hj xs u req place.call
  have slotPaid : Paid P u unit (x.emit j hj xs)
      (fun ys v _ => Returned body entry.pc u ys v) μ :=
    Paid.ofStage st (fun _ _ out => out)
  refine Exists.elim (slotPaid.after (c := SmallDispatch.branchFee (header entry.pc)
    (cursorBits x unit)) (post := fun ys z i =>
      Trail x P body entry unit j (Nat.lt_of_succ_lt hj) ys z
        (k+(scanTicks x (j+1)+i))) ?_) (fun _ next => Paid.before a.go a.live a.paid next)
  intro e he out
  have b := out.bank req.bank (st.segment.physical e he) (st.post e he).2
  have code : P[e.state.pc]? = some (.jmpPos 164 (header entry.pc)) := by
    rw [out.location]; exact place.again
  obtain ⟨z,bj,pc⟩ := jump_free b out.live code
  have t : Turn x P body entry unit j hj xs s u e z := ⟨a,req,⟨μ,st,he⟩,bj,pc⟩
  exact ⟨z,1,bj.go,bj.live,bj.paid,Trail.step prev t⟩

#print axioms Trail.physical
#print axioms Turn.head
#print axioms turn
end CVPRelease.RiseLoop
