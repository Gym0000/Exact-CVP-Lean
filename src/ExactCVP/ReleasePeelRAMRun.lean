import ExactCVP.ReleasePeelRAMOutput

/-! # The complete physical execution through root emission -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.PeelRAM
open LayerInit (Source Valid nextSource)

open Edge (ExactRun)
open LayerInit (ticks rootBudget rootWrites)

noncomputable def finishWrites (a : Source) (B : ℕ) := {204} ∪ rootWrites a B
noncomputable def writes (a : Source) (B : ℕ) := loopWrites a a.j ∪ finishWrites (bottom a) B
noncomputable def budget (a : Source) (B : ℕ) := loopBudget a a.j + (2 + rootBudget (bottom a) B)

/-- This clock contains the actual root consumer length t. -/
def finishTicks (a : Source) (t : ℕ) := 2 + (ticks a.u+t)

/-- The quota transfer and both stages of the root call in one image. -/
structure Root (W : Window) (P : Image) (a : Source) (B : ℕ) (s q w z : CPU) (t : ℕ) : Prop where
  copy : LayerJoin.Cut W P s (block quotaOps) LayerInit.withRoot 2 {204} q
  entry : Entry a B q.mem
  quota : q.mem 204 = (B : ℤ)
  call : LayerInit.RootLinked P q a B w z t
  path : ExactRun W finish s.mem z.mem (finishTicks a t) (finishWrites a B)
  run : execute P (finishTicks a t) s = PMF.pure z
  bound : finishTicks a t ≤ 2 + rootBudget a B

variable {a : Source} {W : Window} {P : Image} {s q w z y : CPU} {B k t : ℕ} {m : Mem}

theorem root (h : Valid a) (e : Entry a B s.mem) (level : a.j = 0)
    (ok : Enough W a B) (live : s.halted = false)
    (placed : At P s.pc (LayerInit.code finish s.pc)) :
    ∃ q w z t, Root W P a B s q w z t := by
  have last : (a.topWindow B).hi ≤ W.hi := by
    have bound := ok.last
    rw [firstFree,bottom_zero level] at bound
    exact bound
  have cap : B ≤ W.hi := by
    have endR : (a.top B).newR+B ≤ W.hi := last
    omega
  obtain ⟨v,copy,ready,quota⟩ := quota_exact h e (ok.room h) cap
  obtain ⟨q,mem,cut⟩ := LayerJoin.cut (d := LayerInit.withRoot) copy rfl live placed
  subst v
  obtain ⟨w,z,t,call,path⟩ := root_call h ready quota level cut.live cut.continuation
  exact ⟨q,w,z,t,cut,ready,quota,call,LayerJoin.append copy (widen path last ok.layer),
    LayerJoin.follow cut.span.run call.returned.span.run,
    Nat.add_le_add_left call.returned.bound 2⟩

/-- The split fixes the physical state at the end of the failed branch,
the live root entry, and the state immediately after root initialization. -/
structure SplitRun (W : Window) (P : Image) (a : Source) (B : ℕ) (s z : CPU) (k : ℕ) : Prop where
  parts : ∃ y q w l t, LoopReturn W P a B s y l ∧
    Root W P (bottom a) B y q w z t ∧
    y.pc = s.pc+473 ∧ q.pc = s.pc+475 ∧ w.pc = s.pc+506 ∧
    k = l + finishTicks (bottom a) t
  exactPath : ExactRun W program s.mem z.mem k (writes a B)
  returned : Groups.Returned W (s.pc+944) P s program (budget a B)
    (writes a B) (Output a B) z k
  paid : RouteKeysRAM.Paid P s z k

/-- Any image containing the relocated 944 instructions can call the text.
All recursive middle visits reuse its unique test and body. -/
theorem execute_all (h : Valid a) (high : 257 < a.p) (e : Entry a B s.mem)
    (ok : Enough W a B) (live : s.halted = false) (placed : At P s.pc (code s.pc)) :
    ∃ z k, SplitRun W P a B s z k := by
  obtain ⟨y,l,middle⟩ := walk h high e ok live placed.first
  have exit := middle.placed live placed.first
  have continuation : At P y.pc (LayerInit.code finish y.pc) := exit.pc.symm ▸ placed.second
  obtain ⟨q,w,z,t,top⟩ := root middle.valid middle.entry (bottom_level a)
    middle.enough exit.live continuation
  have path := LayerJoin.append middle.path top.path
  have run := LayerJoin.follow middle.run top.run
  have result := output middle.valid top.entry top.quota top.call
  have bound : l+finishTicks (bottom a) t ≤ budget a B := Nat.add_le_add middle.bound top.bound
  have done := certify (Q := Output a B) path run live placed (L := s.pc+944) le_rfl bound result
  have first : y.pc = s.pc+473 := exit.pc
  have second : q.pc = s.pc+475 := by
    have pc : q.pc = y.pc+2 := top.copy.pc
    rw [pc,first,Nat.add_assoc]
  have third : w.pc = s.pc+506 := by rw [top.call.initial.pc,second,Nat.add_assoc]
  exact ⟨z,_,⟨y,q,w,l,t,middle,top,first,second,third,rfl⟩,path,done,
    RouteKeysRAM.paid_of_run run done.live⟩

abbrev Physical (P : Image) (a : Source) (B : ℕ) := SplitRun (window a B) P a B

theorem placed (h : Valid a) (high : 257 < a.p) (e : Entry a B s.mem)
    (live : s.halted = false) (atPC : At P s.pc (code s.pc)) :
    ∃ z k, Physical P a B s z k := execute_all h high e (enough ..) live atPC

theorem SplitRun.runs (r : SplitRun W P a B s z k) :
    Runs W program s.mem k (writes a B) (fun v => v = z.mem ∧ Output a B v) :=
  r.exactPath.runs ⟨rfl,r.returned.value⟩

theorem SplitRun.saved (r : SplitRun W P a B s z k) :
    ∀ i ≤ k, ∀ v ∈ (execute P i s).support, SameOutside (writes a B) s.mem v.mem :=
  fun i hi v hv => r.returned.writes.frame i hi v hv

/-- The memory-level interface quantifies over every placement through Steps.
A zero-PC instance supplies the witnesses without constraining caller state. -/
theorem program_run (h : Valid a) (high : 257 < a.p) (e : Entry a B m) :
    Runs (window a B) program m (budget a B) (writes a B) (Output a B) := by
  let s : CPU := { mem := m, pc := 0, time := 0, peak := 0, halted := false }
  obtain ⟨z,k,r⟩ := placed (s := s) h high e rfl (At.self (code 0))
  exact ⟨z.mem,k,r.exactPath.steps,r.returned.bound,r.returned.value,
    r.exactPath.frame,r.exactPath.writes⟩

#print axioms root
#print axioms execute_all
#print axioms placed
#print axioms SplitRun.runs
#print axioms program_run

end CVPRelease.PeelRAM
