import ExactCVP.ReleaseZeroMarksHandoff

/-! # Counting physical random instructions

Count the actual fetches on every supported sequence of transitions,
including the last failed test and both instructions of each transfer.
-/

namespace CVPRelease.ZeroMarks

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LeafBatch (Row Header)
open CVPRelease.Flow (Segment Exit)
open CVP.BinaryFiber
open Guest (Clean)

open LinftySVP.Algorithm (Instr step run_one constState step_const)
open Pilot.B

variable {P : Program} {s z : State} {W : Window} {t : Text} {E : Finset ℕ}
    {n j a b p L C k u F : ℕ}

/-- One coin for exactly a physical random instruction. -/
def coins : Option Instr → ℕ
  | some (.randBit _) => 1
  | _ => 0

def Counts (P : Program) (s : State) (n a : ℕ) : Prop :=
  ∀ q : ℕ → State, q 0 = s → (∀ i < n, q (i+1) ∈ (step P (q i)).support) →
    (∑ i ∈ Finset.range n, coins P[(q i).pc]?) = a

theorem reach {q : ℕ → State} (start : q 0 = s)
    (moves : ∀ i < n, q (i+1) ∈ (step P (q i)).support) (h : j ≤ n) :
    q j ∈ (run P j s).support := by
  induction j with
  | zero => exact (PMF.mem_support_pure_iff ..).mpr start
  | succ i ih =>
    rw [run_add,PMF.mem_support_bind_iff]
    exact ⟨_,ih (by omega),by rw [run_one]; exact moves i h⟩

theorem Counts.seq (h : Counts P s n a)
    (next : ∀ y ∈ (run P n s).support, Counts P y j b) : Counts P s (n+j) (a+b) := by
  intro q start moves
  rw [Finset.sum_range_add,h q start (fun i hi => moves i (by omega))]
  have here := reach start moves (Nat.le_add_right n j)
  rw [next _ here (fun i => q (n+i)) rfl (fun i hi => moves (n+i) (by omega))]

theorem Counts.thenRun (h : Counts P s n a) (go : run P n s = PMF.pure z)
    (tail : Counts P z j b) : Counts P s (n+j) (a+b) := by
  apply h.seq
  intro y hy
  rw [go,PMF.mem_support_pure_iff] at hy
  exact hy.symm ▸ tail

theorem Counts.single {i : Instr} (fetch : P[s.pc]? = some i) : Counts P s 1 (coins (some i)) := by
  intro q start _
  simp [start,fetch]

theorem Counts.silent (h : ∀ i < n, ∀ y ∈ (run P i s).support, coins P[y.pc]? = 0) :
    Counts P s n 0 := by
  intro q start moves
  exact Finset.sum_eq_zero fun i hi => h i (Finset.mem_range.mp hi) _
    (reach start moves (Finset.mem_range.mp hi).le)

theorem Counts.exactRun {v : Memory} (e : Edge.ExactRun W t s.mem v n E)
    (live : s.halted = false) (code : At P s.pc (image t s.pc))
    (det : (image t s.pc).all (fun i => coins (some i) == 0) = true) : Counts P s n 0 := by
  apply Counts.silent
  intro i b y hy
  obtain ⟨op,mem,hit⟩ := MatVec.fetch_local e rfl live code i b y hy
  rw [hit]
  exact eq_of_beq (List.all_eq_true.mp det _ mem)

theorem Counts.blockRun {ops : Ops} {post : Memory → Prop}
    (e : DrawBlock W ops s.mem E post)
    (live : s.halted = false) (code : At P s.pc (image (block ops) s.pc))
    (det : (image (block ops) s.pc).all (fun i => coins (some i) == 0) = true) :
    Counts P s ops.length 0 :=
  Counts.exactRun (Edge.ExactRun.ofBlock ops e.safe e.writes) live code det

theorem Counts.edge {dst : ℕ} (live : s.halted = false)
    (code : At P s.pc [.const ctl 1,.jmpPos ctl dst]) : Counts P s 2 0 := by
  have firstOp : P[s.pc]? = some (.const ctl 1) := by simpa using code 0 (by simp)
  have last : P[(constState s ctl 1).pc]? = some (.jmpPos ctl dst) := by
    change P[s.pc+1]? = _
    simpa using code 1 (by simp)
  have go : run P 1 s = PMF.pure (constState s ctl 1) := by
    rw [run_one,step_const P s ctl 1 live firstOp]
  exact (Counts.single firstOp).thenRun go (Counts.single last)

theorem store_count (high : 257 < p) (top : p+(L+1) ≤ W.hi)
    (ready : DrawReady p (L+1) s.mem) (placed : At P s.pc (image drawLoop s.pc))
    (bit : Bool) : Counts P (drawBit (drawTest s) bit) 6 0 := by
  have loop : At P s.pc (fragment ctl (.whilePos 21 (lowered drawBody)) s.pc) := placed
  obtain ⟨_,_,body,back⟩ := loop.whileParts
  let x := drawBit (drawTest s) bit
  have xp : x.pc = s.pc+3+1 := congrArg (·+1) (drawTest_on ready)
  have site : At P x.pc (image (block drawStoreOps) x.pc) := by rw [xp]; exact body.second
  have e := drawStore_ok high top ready bit
  obtain ⟨span,_,pc,live,_⟩ := DrawBlock.placed (s := x) e rfl site
    (drawPlacement_end site (by decide))
  have tail : At P (drawExec drawStoreOps x).pc [.const ctl 1,.jmpPos ctl s.pc] := by
    rw [pc,xp]
    exact back
  exact (Counts.blockRun (s := x) e rfl site rfl).thenRun span.run (Counts.edge live tail)

theorem loop_count (high : 257 < p) (top : p+L ≤ W.hi) (ready : DrawReady p L s.mem)
    (live : s.halted = false) (placed : At P s.pc (image drawLoop s.pc)) :
    Counts P s (drawLoopTicks L) L := by
  induction L generalizing p s with
  | zero =>
    have loop : At P s.pc (fragment ctl (.whilePos 21 (lowered drawBody)) s.pc) := placed
    obtain ⟨test,last,_,_⟩ := loop.whileParts
    have off : ¬0 < s.mem 21 := by rw [ready.left]; omega
    have pc : (drawTest s).pc = s.pc+1 := by
      simp [drawTest,LinftySVP.Algorithm.Structured.testState_pc,off]
    have go : run P 1 s = PMF.pure (drawTest s) := test_run live test
    exact (Counts.single test).thenRun go (Counts.edge rfl (pc.symm ▸ last))
  | succ L ih =>
    have loop : At P s.pc (fragment ctl (.whilePos 21 (lowered drawBody)) s.pc) := placed
    obtain ⟨test,_,body,_⟩ := loop.whileParts
    have go : run P 1 s = PMF.pure (drawTest s) := test_run live test
    have flip : At P (drawTest s).pc (fragment ctl (.atom (.fairBit 23)) (drawTest s).pc) := by
      rw [drawTest_on ready]
      exact body.first
    have get : P[(drawTest s).pc]? = some (.randBit 23) := by
      have op := flip 0 (show 0 < 1 by decide)
      rw [Nat.add_zero] at op
      exact op
    have draw : run P 1 (drawTest s) = LinftySVP.Algorithm.coin.map (drawBit (drawTest s)) :=
      run_atom P ctl (.fairBit 23) _ rfl flip
    have tail (bit : Bool) : Counts P (drawBit (drawTest s) bit) (6+drawLoopTicks L) L := by
      obtain ⟨span,_,pc,on,_,next⟩ := drawNext_ok high top ready placed bit
      have site : At P (drawNext s bit).pc (image drawLoop (drawNext s bit).pc) := pc.symm ▸ placed
      have later := ih (p := p+1) (by omega) (by omega) next on site
      have count := (store_count high top ready placed bit).thenRun span.run later
      rwa [Nat.zero_add] at count
    have one : Counts P (drawTest s) (1+(6+drawLoopTicks L)) (1+L) := by
      apply (Counts.single get).seq
      intro y hy
      rw [draw,PMF.mem_support_map_iff] at hy
      obtain ⟨b,_,rfl⟩ := hy
      exact tail b
    have both := (Counts.single test).thenRun go one
    rw [show drawLoopTicks (L+1) = 1+(1+(6+drawLoopTicks L)) by unfold drawLoopTicks; omega]
    rwa [show coins (some (.jmpPos 21 (s.pc+3))) = 0 from rfl,Nat.zero_add,Nat.add_comm 1 L] at both

theorem tape_count (high : 257 < p) (top : p+L ≤ W.hi) (a : TapeRAM.Args s.mem p L)
    (live : s.halted = false) (code : At P s.pc (image TapeRAM.tapeText s.pc)) :
    Counts P s (TapeRAM.tapeTicks L) L := by
  obtain ⟨span,_,on,args,_,draw⟩ := TapeRAM.tape_transition high top a live code
  let x := TapeRAM.writerEntry s
  have head : At P x.pc (image (block drawInitOps) x.pc) := draw.first
  have init := drawInit_ok high top args.start args.stop
  obtain ⟨path,_,pc,ok,ready⟩ := DrawBlock.placed (s := x) init on head
    (drawPlacement_end head (by decide))
  have loop : At P (drawExec drawInitOps x).pc (image drawLoop (drawExec drawInitOps x).pc) :=
    pc ▸ draw.second
  have tail := loop_count high top ready ok loop
  have part := (Counts.blockRun init on head rfl).thenRun path.run tail
  have all := (Counts.blockRun (TapeRAM.descriptor_ok high top a) live code.first rfl).thenRun
    span.run part
  rwa [Nat.zero_add,Nat.zero_add] at all

theorem Empty.count {yes : Text} (e : Empty yes P s z F n u) : Counts P s 9 0 := by
  apply Counts.silent
  intro i b y hy
  obtain ⟨op,hit,h,_⟩ := e.fetch i b y hy
  rw [hit]
  cases op <;> simp_all [direct,coins]

#print axioms coins
#print axioms tape_count
#print axioms Empty.count

end CVPRelease.ZeroMarks
