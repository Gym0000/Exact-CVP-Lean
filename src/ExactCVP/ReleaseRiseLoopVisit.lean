import ExactCVP.ReleaseRiseLoopBank

/-! # Reading a record and dispatching on the decremented count -/
namespace CVPRelease.RiseLoop

open LinftySVP.Algorithm (Program Memory State run addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside testState testState_pc)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagImage (Local Stage)
open SpineLaw (Table Width)
open SmallDispatch (branchFee)

variable {m n j unit target r val w k : ℕ} {P body : Program}
  {x : Input m n} {entry s t u z : State} {xs : Table}

/-- The actual price includes the absolute target and the register value
tested by the instruction, even on an untaken branch. -/
structure Jump (P : Program) (r target w : ℕ) (s t : State) : Prop where
  fetch : P[s.pc]? = some (.jmpPos r target)
  go : run P 1 s = PMF.pure t
  live : t.halted = false
  same : t.mem = s.mem
  location : t.pc = if 0 < s.mem r then target else s.pc + 1
  price : t.time = s.time + (1 + addressBits r + addressBits target +
    LinftySVP.Algorithm.bits (s.mem r))
  paid : t.time ≤ s.time + branchFee target w

theorem jump (low : r < 256) (load : s.mem r = (val : ℤ)) (size : val.size ≤ w)
    (live : s.halted = false) (code : P[s.pc]? = some (.jmpPos r target)) :
    ∃ t, Jump P r target w s t := by
  have a := Clear.Path.jump (E:=∅) live code load
  have small : addressBits r ≤ 8 := Nat.size_le.mpr low
  change addressBits val ≤ w at size
  refine ⟨testState r target s,code,a.run_eq,a.live,rfl,testState_pc ..,?_,?_⟩
  · rw [load]; exact a.time
  · rw [a.time]; unfold branchFee; omega

theorem jump_free (b : Bank x entry unit xs s.mem) (live : s.halted = false)
    (code : P[s.pc]? = some (.jmpPos 164 target)) :
    ∃ t, Jump P 164 target (cursorBits x unit) s t ∧ t.pc = target := by
  obtain ⟨t,a⟩ := jump (by decide) b.cursor b.size live code
  have pos : 0 < s.mem 164 := b.cursor.symm ▸ Int.natCast_pos.mpr b.positive
  exact ⟨t,a,by rw [a.location,ite_eq_left pos]⟩

noncomputable def scanCost (x : Input m n) (pc : ℕ) :=
  SpineRise.timeBound n x.fieldBits (SpineRise.address x.d n (header pc + 70))
    (SpineRise.stepBound n) + branchFee (slot pc) n.size

noncomputable def scanTicks (x : Input m n) (j : ℕ) := SpineRise.ticks x.frames j + 1

noncomputable def turnCost (x : Input m n) (unit pc : ℕ) :=
  scanCost x pc + (unit + branchFee (header pc) (cursorBits x unit))

noncomputable def finishCost (x : Input m n) (body : Program) (unit pc : ℕ) :=
  scanCost x pc + branchFee (donePC body pc) (cursorBits x unit)

/-- At most n chargeable emissions, with one additional read of the original. -/
noncomputable def budget (x : Input m n) (body : Program) (unit pc : ℕ) :=
  bootCost x.firstFree + n * turnCost x unit pc + finishCost x body unit pc

/-- A visit and the next real instruction, which reads 218. -/
structure Scan (x : Input m n) (P : Program) (pc j : ℕ) (hj : j < x.frames.length)
    (s u : State) : Prop where
  location : s.pc = header pc
  path : ∃ t, SpineRise.Visit x.d x.fieldBits x.seed x.frames j hj P s t (header pc + 70) ∧
    Jump P 218 (slot pc) n.size t u

variable {pc : ℕ} {hj : j < x.frames.length}

theorem scan (h : Start x entry) (place : Sites P body entry.pc)
    (ready : Head x entry unit j hj xs s) :
    ∃ u, Scan x P entry.pc j hj s u := by
  have code : At P s.pc (SpineRise.program s.pc) := by rw [ready.location]; exact place.reader
  obtain ⟨t,out,go⟩ := SpineRise.placed h.schedule h.high hj ready.ready ready.live
  have a := go P code (header entry.pc + 70) (by rw [ready.location])
  have test : P[t.pc]? = some (.jmpPos 218 (slot entry.pc)) := by
    rw [a.placed.exec.pc,SpineRise.text_size,ready.location]
    exact place.test
  have small : j ≤ n := by have := x.length; omega
  obtain ⟨u,jump⟩ := jump (by decide) out.loaded.count (Nat.size_le_size small)
    a.placed.exec.live test
  exact ⟨u,ready.location,t,a,jump⟩

namespace Scan

variable (a : Scan x P pc j hj s u)
include a

theorem result : SpineRise.Result x.d x.seed x.frames j hj u.mem := by
  obtain ⟨t,v,b⟩ := a.path
  rw [b.same]
  exact v.one.result

theorem frame : SameOutside SpineRise.writes s.mem u.mem := by
  obtain ⟨t,v,b⟩ := a.path
  rw [b.same]
  exact v.placed.exec.frame

theorem go : run P (scanTicks x j) s = PMF.pure u := by
  obtain ⟨t,v,b⟩ := a.path
  exact SpineRAM.join_run v.placed.exec.span.run b.go

theorem live : u.halted = false := by
  obtain ⟨_,_,b⟩ := a.path
  exact b.live

theorem paid : u.time ≤ s.time + scanCost x pc := by
  obtain ⟨_,v,b⟩ := a.path
  exact (b.paid.trans (Nat.add_le_add_right v.placed.time _)).trans_eq (Nat.add_assoc ..)

theorem branch : u.pc = if 0 < j then slot pc else header pc + 71 := by
  obtain ⟨_,v,b⟩ := a.path
  simp only [b.location,v.one.result.loaded.count,Int.natCast_pos,v.placed.exec.pc,
    SpineRise.text_size,a.location]

/-- The deterministic library and machine judgments use the same invocation.
The frame guarantee for this interval includes all published child data. -/
theorem library (h : Start x entry) :
    let ticks := SpineRise.rawTicks s.mem
    Runs (SpineRise.window x.d n x.fieldBits) SpineRise.text s.mem ticks SpineRise.writes
      (fun v => v = u.mem) ∧
    PrefixIn SpineRise.text s.mem ticks SpineRise.writes ∧
    SameOutside SpineRise.writes s.mem u.mem ∧
    WordsAt u.mem 170 (SpineRise.portWords s.mem) ∧
    u.mem 217 = s.mem 217 - 6 ∧ u.mem 218 = s.mem 218 - 1 ∧
    run P (ticks+1) s = PMF.pure u := by
  intro ticks
  obtain ⟨t,v,b⟩ := a.path
  have raw := v.one.raw h.schedule
  have e := v.placed.exec
  have eq : ticks = SpineRise.ticks x.frames j := v.one.earlier.2
  rw [eq,b.same]
  exact ⟨⟨_,_,e.path,le_rfl,rfl,e.frame,e.pre⟩,e.pre,e.frame,raw.2.2.2,raw.1,raw.2.1,a.go⟩

end Scan

/-- The hypothesis can be used only at the auxiliary entry with this exact
reachable child. The record immediately preceding the current record supplies
the target, even when their start offsets coincide. -/
structure Request (x : Input m n) (P : Program) (entry : State) (unit j : ℕ)
    (hj : j+1 < x.frames.length) (xs : Table) (u : State) : Prop where
  location : u.pc = slot entry.pc
  live : u.halted = false
  reached : ∃ k, u ∈ (run P k entry).support
  bank : Bank x entry unit xs u.mem
  width : Width x.frames[j+1].remaining xs
  member : xs ∈ (x.dist (j+1)).support
  current : SpineRise.Result x.d x.seed x.frames (j+1) hj u.mem
  parent : SpineRise.Emit x.d x.fieldBits x.seed (x.frames[j]'(Nat.lt_of_succ_lt hj))
    x.frames[j+1] j u.mem
  incoming : ∃ s, Head x entry unit (j+1) hj xs s ∧ Scan x P entry.pc (j+1) hj s u

/-- One conditional law for the one physically installed code image. -/
def Single (x : Input m n) (P body : Program) (entry : State) (unit : ℕ) : Prop :=
  ∀ j (hj : j+1 < x.frames.length) xs u,
    Request x P entry unit j hj xs u → At P (slot entry.pc) (installed body entry.pc) →
    ∃ μ, Stage P u unit (x.emit j hj xs) (Returned body entry.pc u) μ

theorem request {hj : j+1 < x.frames.length} (h : Start x entry)
    (ready : Head x entry unit (j+1) hj xs s)
    (p : s ∈ (run P k entry).support) (a : Scan x P entry.pc (j+1) hj s u) :
    Request x P entry unit j hj xs u := by
  refine ⟨by rw [a.branch,ite_eq_left (Nat.succ_pos j)],a.live,⟨k + scanTicks x (j+1),?_⟩,
    ready.bank.keep a.frame,ready.width,ready.member,a.result,a.result.emit h.schedule,
    s,ready,a⟩
  rw [LinftySVP.Algorithm.run_add,PMF.mem_support_bind_iff]
  exact ⟨s,p,by rw [a.go,PMF.mem_support_pure_iff]⟩

#print axioms scan
#print axioms Scan.library
#print axioms request
end CVPRelease.RiseLoop
