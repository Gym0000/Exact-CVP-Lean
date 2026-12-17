import ExactCVP.ReleaseRouteKeysRAMPlaced

/-!
# Locating each visit inside the full caller execution

The first guard is just after setup. Each successful guard contributes a
test, a fixed-cost body and a two-instruction back edge. The visit theorem
extracts both actual breakpoint states for any original identifier.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteKeysRAM

open LinftySVP.Algorithm renaming State → CPU, Program → Image, Instr → Opcode,
  run → execute, step → machineStep, instructionCost → tariff
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

open LinftySVP.Algorithm renaming run_add → execute_add

variable {P : Image} {s z q : CPU} {a : Table} {W : Window} {i : Fin a.u} {k : ℕ}

theorem setup_size : (lowered setup).size = 24 := rfl

def guardTick (a : Table) (k : ℕ) := setupTicks a.b + k*(a.priceRow+3)
def entryTick (a : Table) (i : Fin a.u) := guardTick a (a.u-(i.val+1)) + 1

structure Guard (P : Image) (s : CPU) (a : Table) (k : ℕ) (q : CPU) : Prop where
  path : execute P (guardTick a k) s = PMF.pure q
  pc : q.pc = s.pc+24
  live : q.halted = false
  code : At P q.pc (fragment ctl (lowered loop) q.pc)
  cursor : Cursor a (a.u-k) q.mem

structure Visit (W : Window) (P : Image) (s : CPU) (a : Table) (i : Fin a.u)
    (x y : CPU) : Prop where
  start : execute P (entryTick a i) s = PMF.pure x
  pc : x.pc = s.pc+27
  live : x.halted = false
  cursor : Cursor a (i.val+1) x.mem
  body : RowPlaced W P x a i y
  stop : execute P (entryTick a i+a.priceRow) s = PMF.pure y
  beforeReturn : entryTick a i+a.priceRow < a.clock

private theorem first_guard (l : Layout a W) (h : Input a s.mem) (live : s.halted = false)
    (placed : At P s.pc (code s.pc)) : ∃ q, Guard P s a 0 q := by
  change At P s.pc (fragment ctl (lowered (.seq setup (.seq loop finish))) s.pc) at placed
  obtain ⟨q,beg⟩ := (setup_exact l h).placed live placed.first (L := s.pc+24) (by rw [setup_size])
  have pos : q.pc = s.pc+(lowered setup).size := beg.pc
  refine ⟨q,by simpa [guardTick] using beg.span.run,by rw [pos,setup_size],beg.live,?_,?_⟩
  · rw [pos]
    exact placed.second.first
  · refine ⟨?_,fun t ht => by omega⟩
    rw [Nat.sub_zero,a.peak_empty]
    exact beg.value

theorem entry_lt (a : Table) (i : Fin a.u) : entryTick a i + a.priceRow < a.clock := by
  have small := Nat.mul_le_mul_right (a.priceRow+3)
    (show a.u-(i.val+1)+1 ≤ a.u by omega)
  rw [Nat.succ_mul] at small
  rw [a.clock_formula,entryTick,guardTick,setupTicks]
  omega

private theorem follow {u : CPU} {j : ℕ} (first : execute P k s = PMF.pure q)
    (tail : execute P j q = PMF.pure u) : execute P (k+j) s = PMF.pure u := by
  rw [execute_add,first,PMF.pure_bind,tail]

private theorem advance (l : Layout a W) (g : Guard P s a k q)
    (id : i.val+1+k = a.u) :
    (∃ x y, Visit W P s a i x y) ∧ ∃ z, Guard P s a (k+1) z := by
  have start : Cursor a (i.val+1) q.mem := by rw [show i.val+1 = a.u-k by omega]; exact g.cursor
  have on : 0 < q.mem 60 := by rw [start.live.count]; omega
  have parts : At P q.pc (fragment ctl (.whilePos 60 (lowered row)) q.pc) := g.code
  obtain ⟨test,_,branch,edge⟩ := parts.whileParts
  let x := testState 60 (q.pc+3) q
  have pc : x.pc = q.pc+3 := by simp [x,LinftySVP.Algorithm.Structured.testState_pc,on]
  have atRow : At P x.pc (fragment ctl (lowered row) x.pc) := pc.symm ▸ branch
  obtain ⟨y,r⟩ := row_placed (s := x) (i := i) l start rfl atRow
  have entry : execute P (entryTick a i) s = PMF.pure x := by
    rw [entryTick,show a.u-(i.val+1) = k by omega]
    exact follow g.path (test_run g.live test)
  have body := follow entry r.returned.span.run
  refine ⟨⟨x,y,entry,by rw [pc,g.pc],rfl,start,r,body,entry_lt a i⟩,?_⟩
  have backAt : At P y.pc [.const ctl 1,.jmpPos ctl q.pc] := by
    rw [r.returned.pc,pc]
    exact edge
  let z := transfer ctl q.pc y
  have back : execute P 2 y = PMF.pure z := run_transfer _ _ _ _ r.returned.live backAt
  have same : z.pc = q.pc := transfer_pc ..
  have cost : guardTick a (k+1) = entryTick a i+a.priceRow+2 := by
    rw [entryTick,show a.u-(i.val+1) = k by omega,guardTick,guardTick,Nat.succ_mul]
    omega
  refine ⟨z,cost.symm ▸ follow body back,same.trans g.pc,rfl,same.symm ▸ g.code,?_⟩
  rw [show a.u-(k+1) = i.val by omega,show z.mem = y.mem.update ctl 1 from transfer_mem ..]
  exact r.returned.value.ctrl l

theorem guard_placed (l : Layout a W) (h : Input a s.mem) (live : s.halted = false)
    (placed : At P s.pc (code s.pc)) (hk : k ≤ a.u) : ∃ q, Guard P s a k q := by
  induction k with
  | zero => exact first_guard l h live placed
  | succ k ih =>
    obtain ⟨q,g⟩ := ih (by omega)
    let t : Fin a.u := ⟨a.u-(k+1),by omega⟩
    exact (advance (i := t) l g (by dsimp [t]; omega)).2

/-- The price, exact breakpoints and frame for each individual visit all
refer to the same caller program and the same original entry state. -/
theorem table_visits (l : Layout a W) (h : Input a s.mem) (live : s.halted = false)
    (placed : At P s.pc (code s.pc)) :
    ∃ z, Placed W P s a z ∧ ∀ i : Fin a.u, ∃ x y, Visit W P s a i x y := by
  obtain ⟨z,r⟩ := table_placed l h live placed
  refine ⟨z,r,fun i => ?_⟩
  obtain ⟨q,g⟩ := guard_placed l h live placed (Nat.sub_le a.u (i.val+1))
  exact (advance (i := i) l g (by omega)).1

end CVPRelease.RouteKeysRAM
