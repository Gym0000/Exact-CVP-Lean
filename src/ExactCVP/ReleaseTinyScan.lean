import ExactCVP.ReleaseDigitRAM
import ExactCVP.ReleaseBackRAM
import ExactCVP.ReleaseScoreRAM
import ExactCVP.ReleaseTinyScanCarry

/-!
# Ordered small-rank candidate array on the logarithmic-cost RAM

The input header is the rank in 210, right-hand side pointer in 213,
free pointer in 216 and matrix pointer in 218. The read-only arrays are
above control cell 256 and end no later than the free pointer. There are
no entry conditions on other memory. The n words starting at the free
pointer are reused for offsets. The candidate table follows immediately.

* `release` gives one return state, including the compositional run, the
  placed deterministic execution, the actual leaf list and resource bounds.
* `contract` and `placed` support larger caller windows. `from_memory` uses
  flat magnitude bounds and the table and vector views of the input.
* `iterations` locates both subcalls and the failed test using the count
  produced at ordinal zero. `stores_at` locates each offset, clear and
  result store. `Execution.indirect_safe` covers all indirect transfers.
* The return header in 210 through 216 holds n, n, C, b, table, count and
  the next free address. `Output.select_run` demonstrates the interface.
* `empty`, `Test.signed`, `Test.nonzero_pc` and `Test.carry` cover boundaries.
-/

namespace CVPRelease.TinyScan

open LinftySVP.Algorithm (Memory bits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec digits solve)
open Tiny (leafCount)
open ScoreRAM (Traced)
open Edge (RowAt TableAt ExactRun Observed Log)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

variable {W : Window} {p : Ports} {n w a j L : ℕ} {C : Table n} {b : Vec n}
  {P : Program} {s z : State}

variable {m : ℕ} {A : Spec.Basis m n} {t : Fin m → ℚ}

/-- The quantifier over visited ordinals is bounded by the first physical
return in 220. The register contains a fresh product on every pass. -/
theorem iterations (l : Separate p n) (h : Input p C b s.mem) (f : Fits w C b)
    (live : s.halted = false) (code : At P s.pc (program s.pc)) :
    ∃ d u r y, Calls p w C b 0 P s d u r y ∧
      (u.mem 220).toNat = leafCount n ∧
      (∀ i : Fin n, u.mem (p.free+i.val) = -(Tiny.window i.val : ℤ)) ∧
      (∀ a < (u.mem 220).toNat, ∃ da ua ra ya,
        Calls p w C b a P s da ua ra ya ∧ ua.mem 220 = u.mem 220 ∧
        RowAt ya.mem (base p n + a*n) (candidate C b a) ∧
        backTick n a + BackRAM.backTicks n n < testTick n (a+1)) ∧
      ∃ last, Here P s (testTick n (u.mem 220).toNat) (s.pc+6) loopText last ∧
        last.mem 30 = 0 ∧ last.mem 31 = u.mem 220 ∧ last.mem 214 = (stop p n : ℤ) := by
  obtain ⟨d,u,r,y,c,lim,offsets,_⟩ := first (concrete l w) h f (wide_enough ..) live code
  refine ⟨d,u,r,y,c,lim,offsets,?_,?_⟩
  · rw [lim]
    intro a ha
    obtain ⟨da,ua,ra,ya,g⟩ := calls_at (concrete l w) h f (wide_enough ..) live code ha
    refine ⟨da,ua,ra,ya,g,g.offsets.count.trans c.offsets.count.symm,g.solved.values,?_⟩
    unfold backTick digitTick testTick period bodyTicks
    rw [Nat.succ_mul]
    omega
  · rw [lim]
    obtain ⟨last,pos,inv⟩ := test_at (concrete l w) h f (wide_enough ..) live code le_rfl
    exact ⟨last,pos,inv.off,inv.ready.ordinal.trans c.offsets.count.symm,inv.ready.dest⟩

/-- One fixed returning fragment. All postconditions refer to the same
physical state, including the ordered list read via registers 214 and 215.
Only the list identification needs the rational cache equations. -/
theorem release (l : Separate p n) (h : Input p C b s.mem) (f : Fits w C b)
    (target : Backsolve.Target C b A t)
    (live : s.halted = false) (code : At P s.pc (program s.pc)) :
    ∃ z : State,
      Execution (machineWindow p n w) (s.pc+102) p w C b P s z ∧
      Resources p n w P s z ∧
      Runs (machineWindow p n w) text s.mem (ticks n) (writes p n) (fun u =>
        u = z.mem ∧ Output p w C b u ∧ SameOutside (writes p n) s.mem u ∧
        readRows u n = (Tiny.explore A t (Tiny.table A) n (fun _ => 0)).leaves) ∧
      PrefixIn text s.mem (ticks n) (writes p n) ∧
      run P (ticks n) s = PMF.pure z ∧ z.pc = s.pc+102 ∧ z.halted = false ∧
      z.mem 214 = (base p n : ℤ) ∧ z.mem 215 = (leafCount n : ℤ) ∧
      z.mem 216 = (stop p n : ℤ) ∧ z.mem 220 = (leafCount n : ℤ) ∧
      TableAt z.mem p.matrix C ∧ RowAt z.mem p.target b ∧
      TableAt z.mem (base p n) (candidates C b) ∧
      readRows z.mem n = (Tiny.explore A t (Tiny.table A) n (fun _ => 0)).leaves ∧
      PrefixBounds P s (ticks n) (stop p n) (wordBound p n w (s.pc+102)) ∧
      z.time ≤ s.time + charge p n w (s.pc+102) ∧
      WritePrefix P s (ticks n) (writes p n) ∧
      (∀ j ≤ ticks n, ∀ v ∈ (run P j s).support, SameOutside (writes p n) s.mem v.mem) ∧
      (∀ j < ticks n, ∀ v ∈ (run P j s).support,
        Allowed p w C b s.mem (Chunks.indirect v.mem P[v.pc]?)) := by
  obtain ⟨z,e⟩ := execution l h f live code
  have table := e.out.table
  have leaves := e.out.leaves target
  obtain ⟨det, bounds, _, price⟩ := e.paid
  exact ⟨z,e,e.resources l h f live code,
    e.path.runs ⟨rfl, e.out, e.path.frame, leaves⟩, e.path.writes, det, e.next, e.live,
    table.args.coeff, table.args.count, table.args.dest, e.out.count,
    table.xs, table.vs, table.zs, leaves, bounds, price, e.stores, e.frame,
    e.indirect_safe (concrete l w) h f (wide_enough ..) live code⟩

#print axioms initOps
#print axioms digitOps
#print axioms backOps
#print axioms advanceOps
#print axioms returnOps
#print axioms digitCall
#print axioms backCall
#print axioms body
#print axioms loopText
#print axioms text
#print axioms program
#print axioms ticks
#print axioms width
#print axioms charge
#print axioms clean
#print axioms text_size
#print axioms ticks_eq
#print axioms ticks_le
#print axioms exact_run
#print axioms contract
#print axioms placed
#print axioms execution
#print axioms from_memory
#print axioms first
#print axioms calls_at
#print axioms iterations
#print axioms stores_at
#print axioms word_safe
#print axioms Execution.paid
#print axioms Execution.protected
#print axioms Execution.resources
#print axioms Execution.indirect_safe
#print axioms Output.leaves
#print axioms Output.select_run
#print axioms empty
#print axioms Test.signed
#print axioms Test.nonzero_pc
#print axioms Test.carry
#print axioms release

end CVPRelease.TinyScan
