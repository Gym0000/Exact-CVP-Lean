import ExactCVP.ReleaseShearMatrixRAMBounds

/-! # Arbitrary placement, exact price trace and sparse space -/

namespace CVPRelease.ShearMatrixRAM

open CVP.BinaryFiber CVP.CircleKeys
open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun Observed Log)
open Chunks (Access Follows indirect blockLog)

open LinftySVP.Algorithm (Instr space instructionCost)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open GaussRAM (PriceTrace)

variable {a : Request} {W : Window} {P : Program} {s z : State}

def limit (a : Request) :=
  max (max (a.src+a.area) (a.mat+a.cells)) (max (a.diag+a.n) (a.lift+a.area))

def window (a : Request) : Window := ⟨258,limit a,a.width,by decide⟩

theorem Layout.tight (l : Layout a W) : Layout a (window a) :=
  ⟨l.src,l.mat,l.diag,l.lift,(le_max_left ..).trans (le_max_left ..),
    (le_max_right ..).trans (le_max_left ..),(le_max_left ..).trans (le_max_right ..),
    (le_max_right ..).trans (le_max_right ..),l.source,l.md,l.mb,l.db,le_rfl⟩

def capacity (a : Request) := 21 + (a.cells+a.n+a.area)

theorem writes_card (a : Request) : (writes a).card ≤ capacity a := by
  unfold writes buffers capacity
  have sc : scratch.card = 21 := by decide
  refine (Finset.card_union_le ..).trans (Nat.add_le_add sc.le
    ((Finset.card_union_le ..).trans (Nat.add_le_add ((Finset.card_union_le ..).trans ?_) ?_)))
  · simp [rg]
  · simp [rg]

theorem Layout.inside (l : Layout a W) (i : ℕ) (hi : i ∈ writes a) : i < W.hi := by
  have := l.room
  have := l.matEnd
  have := l.diagEnd
  have := l.liftEnd
  simp only [writes, buffers, Finset.mem_union, mem_scratch, mem_rg] at hi
  omega

/-- A is the address width including the placed return PC. -/
def charge (a : Request) (A : ℕ) :=
  (1+3*A+Nat.pow (a.J+16+A+3) 2)*budget a.n a.J

theorem charge_eq (a : Request) (pc : ℕ) :
    (window a).unit (pc+73)*budget a.n a.J = charge a (addressBits (max (limit a) (pc+73))) := rfl

/-- All fields concern the very same run in the actual enclosing program. -/
structure Execution (a : Request) (P : Program) (s z : State) : Prop where
  result : Result a s.mem z.mem
  trace : Trace (window a) text s.mem z.mem (ticks a) (writes a) (schedule a) (rounds a)
  returned : run P (ticks a) s = PMF.pure z
  pc : z.pc = s.pc+73
  live : z.halted = false
  prefixWrites : WritePrefix P s (ticks a) (writes a)
  during : ∀ j ≤ ticks a, ∀ v ∈ (run P j s).support,
    SameOutside (writes a) s.mem v.mem ∧ Input a v.mem ∧
      ∀ i, 40 ≤ i → i ≤ 255 → v.mem i = s.mem i
  accesses : Follows P s (schedule a)
  totals : ∀ g c j, Total P s (ticks a) (weight g c j) (rounds a*(g+c+j))
  prices : ∃ q op, PriceTrace P s z (ticks a) q op ∧
    z.time = s.time + ∑ j ∈ Finset.range (ticks a), instructionCost (q j).mem (op j)
  span : Span (window a) (s.pc+73) P s z (ticks a)
  time : z.time ≤ s.time + charge a (addressBits (max (limit a) (s.pc+73)))
  data : ShearRAM.DataBound (window a) P s (ticks a)
  peak : z.peak ≤ max s.peak (space s.mem + ShearRAM.extra (window a) (capacity a))
  memory : ∀ j ≤ ticks a, ∀ v ∈ (run P j s).support,
    space v.mem ≤ space s.mem + ShearRAM.extra (window a) (capacity a)

theorem placed (l : Layout a W) (h : Input a s.mem) (live : s.halted = false)
    (atEntry : At P s.pc (code s.pc)) : ∃ z, Execution a P s z := by
  obtain ⟨u,path,out⟩ := exact_run l.tight h
  obtain ⟨z,mem,pc,alive,span⟩ := path.steps s rfl
  have actual := span P live atEntry (s.pc+73) (by rw [text_size])
  have wr := path.writes P s rfl live atEntry
  obtain ⟨q,op,tr⟩ := WeighAll.trace_of_steps clean path.steps live atEntry actual.run
  have exactPath : Trace (window a) text s.mem z.mem (ticks a) (writes a) (schedule a) (rounds a) :=
    mem.symm ▸ path
  have data := data_bound l.tight live exactPath atEntry tr
  obtain ⟨peak,space⟩ := ShearRAM.peak tr data wr l.tight.inside (writes_card a)
  refine ⟨z,mem.symm ▸ out,exactPath,actual.run,pc.trans (by rw [text_size]),alive live,
    wr,?_,path.observed P s rfl live atEntry,path.controls P s rfl live atEntry,
    ⟨q,op,tr,tr.time⟩,actual,?_,data,peak,space⟩
  · intro j hj v hv
    have fr := wr.frame _ hj _ hv
    exact ⟨fr,h.frame l fr,fun i lo hi => fr _ (l.reg i lo hi)⟩
  · rw [← charge_eq]
    exact actual.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (ticks_le a)) _)

theorem Execution.continue_run (e : Execution a P s z) (more : ℕ) :
    run P (ticks a+more) s = run P more z := by
  rw [LinftySVP.Algorithm.run_add,e.returned, PMF.pure_bind]

/-- The log is the exact sequence of indirect operations fetched along
any concrete price trace of this execution. -/
theorem Execution.transfers (e : Execution a P s z)
    {q : ℕ → State} {op : ℕ → Instr} (tr : PriceTrace P s z (ticks a) q op) :
    (List.ofFn fun i : Fin (ticks a) => indirect (q i.val).mem (some (op i.val))) =
      schedule a := by
  apply List.ext_getElem
  · rw [List.length_ofFn,e.trace.length]
  · intro i hi hj
    have bound : i < ticks a := by simpa using hi
    have hit := e.accesses i hj (q i) (tr.support bound.le)
    rw [tr.fetch i bound] at hit
    simpa only [List.getElem_ofFn] using hit

theorem Execution.counts (e : Execution a P s z) :
    ∃ q op, PriceTrace P s z (ticks a) q op ∧
      z.time = s.time + ∑ j ∈ Finset.range (ticks a), instructionCost (q j).mem (op j) ∧
      let log := List.ofFn fun i : Fin (ticks a) => indirect (q i.val).mem (some (op i.val))
      log.countP isStore = a.cells + 2*a.n + 2*a.area ∧ log.countP isLoad = a.area := by
  obtain ⟨q,op,tr,cost⟩ := e.prices
  refine ⟨q,op,tr,cost,?_⟩
  dsimp only
  rw [e.transfers tr]
  exact ⟨store_count a,load_count a⟩

/-- The three counts include all four failed tests and exit transfers.
Each summand is evaluated on the fetched instruction in the price trace. -/
theorem Execution.controls (e : Execution a P s z)
    {q : ℕ → State} {op : ℕ → Instr} (tr : PriceTrace P s z (ticks a) q op) :
    (∑ i ∈ Finset.range (ticks a), weight 1 0 0 (op i)) = rounds a ∧
    (∑ i ∈ Finset.range (ticks a), weight 0 1 0 (op i)) = rounds a ∧
    (∑ i ∈ Finset.range (ticks a), weight 0 0 1 (op i)) = rounds a := by
  have atOp : ∀ i < ticks a, ∃ v ∈ (run P i s).support, P[v.pc]? = some (op i) :=
    fun i hi => ⟨q i,tr.support hi.le,tr.fetch i hi⟩
  exact ⟨by simpa using e.totals 1 0 0 op atOp,by simpa using e.totals 0 1 0 op atOp,
    by simpa using e.totals 0 0 1 op atOp⟩

theorem clock_decomposition (a : Request) :
    ticks a = 3*rounds a + stores a + a.area +
      (19 + 2*a.exponent + 3*a.cells + 14*a.n + 9*a.area) := by
  rw [ticks_eq, rounds, stores]
  ring

end CVPRelease.ShearMatrixRAM
