import ExactCVP.ReleaseSpineRAM
import ExactCVP.ReleaseForestArgs
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseRecPlan
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseSpineRisePorts
import ExactCVP.ReleaseSpineRiseTests

/-!
# Physical bottom-up projection descriptors

* `program pc` is one 70-instruction returning image. It preserves
  all addresses above 256 and registers 140–169.
  The rank in 205, cursor in 217 and row count in 218 are the live inputs.
  `physical` states the result and exact fuel in terms of entry words.
  `first_step` starts at the physical descent return. `Ready.restore`
  permits arbitrary client work between calls subject to the three ports
  and the table. No initial value of an output or temporary is assumed.
* At offset 25 the count has already decreased. Zero takes the original
  arm at offset 26. A positive count reaches the earlier-row arm at 31.
  `Visit.load` bounds even the signed source of each indirect access.
* Registers 170–175 contain offset, raw numerator, raw denominator, index,
  local cut and terminal bit. Register 176 is the incoming suffix rank.
  Registers 177–179 are the positive unreduced target and 1 for an emit,
  or three zeros for the original forest. `Result.emit`, `Emit.grow` and
  `Emit.nextArgs` identify the earlier scale and current search.
* `loopProgram pc` is the reader alone with a real count-controlled back
  edge. It exposes every return via `Chain.visit`, `Chain.reverse` and
  `Chain.edge`. `instruction_count` gives the exact total. The loop runs no forest.
  `joinedProgram pc` prefixes it with the unmodified 230 instructions
  of SpineRAM. `release` and `full` give the
  live host contracts. `from_output` and `from_stored` support other hosts.
* Build in dependency order with the common stem ReleaseSpineRise and
  suffixes Code, Path, Counters, Fetch, Scale, Current, Parent, Step, Loop,
  Budget, Visit, Chain, Meaning, Projection, Interface, Handoff, Ports,
  Joined, Boundary, Fixture, Tests, then this file.
-/

namespace CVPRelease.SpineRise

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open PickScan (Fraction power)
open Spine (Frame plan)
open SpineRAM (top record actual Stored)
variable {n b i j d lo hi : ℕ} {u v w : Memory} {p q : Fraction} {W : Window}
  {sq : Fin n → ℚ} {s : ℚ} {f g : Frame n} {fs : List (Frame n)}
variable {k L T : ℕ} {entry z e : State} {P : Program} {x : Text}
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis)
open LevelReuse (Cache)
open WindowStep (Input inputBits)

variable {m a : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {C : Cache n} {mid : State}

/-- Exactly one original return costs 31 instructions, its loop overhead
costs three and the exit costs three. Each other row pays for the previous
index. The last chronological index is excluded from the sum. -/
theorem instruction_count (fs : List (Frame n)) (k : ℕ) (hk : k+1 ≤ fs.length) :
    fuel fs (k+1) = 37 + k*(57+7*Regime.logarithm n) +
      144*Regime.logarithm n*((fs.take k).map (fun f => f.result.index)).sum := by
  induction k with
  | zero =>
    simp only [fuel_succ,fuel_zero,roundTicks,ticks_zero,List.take_zero,List.map_nil,
      List.sum_nil,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
  | succ k ih =>
    rw [fuel_succ fs (k+1),roundTicks,ticks_succ (show k+1 < fs.length from hk),
      ih (by omega), List.take_succ_eq_append_getElem (by omega), List.map_append,
      List.sum_append,List.map_singleton,List.sum_singleton,depth,Regime.logarithm,
      ScalarBounds.bits_eq_size]
    ring

/-- Direct one-step interface at the end of a placed SpineRAM descent.
The bottom row is always terminal. Its mode is determined separately. -/
theorem first_step (hn : 0 < n) (down : SpineRAM.Placed a d sq s C p P entry mid L)
    (site : At P mid.pc (program mid.pc)) :
    let fs := plan sq s n
    let j := fs.length-1
    let b := fieldBudget C p
    let k := rawTicks mid.mem
    ∃ (hj : j < fs.length) (z : State),
      Visit d b p fs j hj P mid z (mid.pc+70) ∧
      run P k mid = PMF.pure z ∧ z.pc = mid.pc+70 ∧ z.halted = false ∧
      Runs (window d n b) text mid.mem (stepBound n) writes
        (fun v => Ready d p fs j v ∧ WordsAt v 170 (portWords mid.mem)) ∧
      PrefixIn text mid.mem k writes ∧ SameOutside writes mid.mem z.mem ∧
      z.mem 217 = mid.mem 217 - 6 ∧ z.mem 218 = mid.mem 218 - 1 ∧
      WordsAt z.mem 170 (portWords mid.mem) ∧ z.mem 175 = 1 ∧ z.mem 174 = z.mem 176 ∧
      (z.mem 179 = 0 ↔ fs.length = 1) ∧
      z.time ≤ mid.time + timeBound n b (address d n (mid.pc+70)) (stepBound n) := by
  intro fs j b k
  have pos : 0 < fs.length := (Spine.length_plan ..).1
  have hj : j < fs.length := by unfold j; omega
  have endAt : j+1 = fs.length := by unfold j; omega
  have rd : Ready d p fs (j+1) mid.mem := by rw [endAt]; exact ready_of_output down.proof.output
  have h := descent_schedule hn down
  obtain ⟨runs,pre,z,visit,go,pc,live,ptr,count,_,words,_,frame,time,_⟩ :=
    physical h down.layout.dest hj rd down.awake site
  have r := visit.one.result
  have stop := (r.terminal h).1.mpr endAt
  refine ⟨hj,z,visit,go,pc,live,runs,pre,frame,ptr,count,words,stop,
    (r.terminal h).2.2.1.mp stop,?_,time⟩
  rw [r.mode.2,r.loaded.count]
  omega

/-- Start without resetting a register. The descent witness supplies all
field bounds. The end of the enclosing program is unrestricted. -/
theorem release (hn : 0 < n) (down : SpineRAM.Placed a d sq s C p P entry mid L)
    (site : At P mid.pc (loopProgram mid.pc)) :
    let fs := plan sq s n
    let F := inputBits C p
    let b := fieldBudget C p
    let k := fuel fs fs.length
    let limit := mid.pc+75
    let addr := address d n limit
    ∃ z, Chain d b sq p fs fs.length P mid z limit ∧
      Runs (window d n b) loop mid.mem (loopBound n) writes
        (Result d p fs 0 (Spine.length_plan sq s n).1) ∧
      PrefixIn loop mid.mem k writes ∧ SameOutside writes mid.mem z.mem ∧
      run P k mid = PMF.pure z ∧ run P (SpineRAM.fuel sq s C p+k) entry = PMF.pure z ∧
      z.pc = limit ∧ z.halted = false ∧
      Stored z.mem d p fs ∧ CacheRAM.Materialized a C z.mem ∧
      z.mem 205 = (n : ℤ) ∧ z.mem 217 = (d : ℤ) ∧ z.mem 218 = 0 ∧
      z.mem 170 = 0 ∧ z.mem 171 = p.num ∧ z.mem 172 = p.den ∧ z.mem 176 = (n : ℤ) ∧
      Original z.mem ∧ k ≤ loopBound n ∧ z.time ≤ mid.time + polynomial n n.size F addr ∧
      SpineRAM.Metered P mid z k addr (wordBound n b addr) writes ∧
      (∀ j ≤ k, ∀ e ∈ (run P j mid).support, Prefix d n b limit mid z e ∧
        CacheRAM.Materialized a C e.mem ∧ Stored e.mem d p fs) ∧
      (∀ j < k, ∀ e ∈ (run P j mid).support, ∀ dst src, P[e.pc]? = some (.load dst src) →
        (d : ℤ) ≤ e.mem src ∧ e.mem src < mid.mem 217) ∧
      ∀ r, run P (k+r) mid = run P r z := by
  intro fs F b k limit addr
  obtain ⟨z,rd,go⟩ := from_placed hn down
  have chain := go P site limit le_rfl
  have ex := chain.placed.exec
  have result := chain.finish (Spine.length_plan ..).1
  obtain ⟨ptr,count,start,num,den,cols,orig,_⟩ := result.original chain.schedule
  have mat := down.proof.output.cache
  have resident {v : Memory} (fr : SameOutside writes mid.mem v) : CacheRAM.Materialized a C v :=
    SpineRAM.cache_keep mat (fun r low _ => preserved fr r (.inl (down.layout.high.trans low)))
  refine ⟨z,chain,⟨z.mem,k,ex.path,ex.count,result,ex.frame,ex.pre⟩,ex.pre,ex.frame,
    ex.span.run,SpineRAM.join_run down.span.run ex.span.run,ex.pc,ex.live,rd.rows,resident ex.frame,
    rd.rank,ptr,count,start,num,den,cols,orig,ex.count,?_,chain.placed.prices,?_,?_,chain.resume⟩
  · rw [← polynomial_eq]; exact chain.placed.time
  · intro j hj e he
    have pre := chain.placed.resources hj he
    exact ⟨pre,resident pre.frame,keep_rows down.layout.dest down.proof.output.rows pre.frame⟩
  · intro j hj e he dst src get
    rw [down.proof.output.cursor]
    have load := chain.placed.load hj he get
    exact ⟨load.1,load.2.1⟩

/-- The combined physical path from raw descent ports. Only the cache and
the six prescribed inputs have to be installed. Values of table cells
before the descent, old control, time, peak and the rest of RAM are free. -/
theorem full (rep : GramRebase.Represents X y D A t) (ind : LinearIndependent ℚ A.col)
    (hn : 0 < n) (lay : SpineRAM.Layout a d n)
    (rank : entry.mem 205 = (n : ℤ)) (base : entry.mem 210 = (a : ℤ))
    (offset : entry.mem 211 = 0) (mat : CacheRAM.Materialized a (cache D X y) entry.mem)
    (pos : 0 < (entry.mem 212 : ℚ) / entry.mem 213)
    (ptr : entry.mem 217 = (d : ℤ)) (live : entry.halted = false)
    (site : At P entry.pc (joinedProgram entry.pc)) :
    let p : Fraction := ⟨entry.mem 212,entry.mem 213⟩
    let s := (entry.mem 212 : ℚ) / entry.mem 213
    let sq := gsLengthSq A
    let C := cache D X y
    let fs := plan sq s n
    let F := inputBits C p
    let k := jointFuel sq s C p
    let E := jointWrites d fs.length
    let L := entry.pc+305
    Runs (jointWindow a d C p) joined entry.mem (SpineRAM.steps n F + loopBound n) E
        (fun v => Result d p fs 0 (Spine.length_plan sq s n).1 v ∧ CacheRAM.Materialized a C v) ∧
    PrefixIn joined entry.mem k E ∧
    ∃ mid z, Joined a d sq s C p P entry mid z L ∧
      run P k entry = PMF.pure z ∧ z.pc = L ∧ z.halted = false ∧
      SameOutside E entry.mem z.mem ∧ z.mem 217 = (d : ℤ) ∧ z.mem 218 = 0 ∧ Original z.mem ∧
      z.time ≤ entry.time + SpineRAM.polynomial n n.size F (SpineRAM.address a d n L) +
        polynomial n n.size F (address d n L) := by
  intro p s sq C fs F k E L
  have input : Input a 0 C p entry.mem := ⟨rank,base,offset,rfl,rfl,mat⟩
  obtain ⟨mid,z,h⟩ := joined_placed rep ind hn lay pos rfl input ptr live site le_rfl
  have last := h.up.finish (Spine.length_plan ..).1
  exact ⟨h.runs,h.trace.writes,mid,z,h,h.run.1,h.run.2.1,h.run.2.2,h.trace.frame,
    last.loaded.ptr,last.loaded.count,last.choice.original rfl,h.time⟩

#print axioms popOps
#print axioms fetchWord
#print axioms currentRegs
#print axioms parentRegs
#print axioms current
#print axioms seekOps
#print axioms sizeOps
#print axioms depthOps
#print axioms scaleOps
#print axioms scale
#print axioms parent
#print axioms original
#print axioms opt
#print axioms text
#print axioms program
#print axioms loop
#print axioms loopProgram
#print axioms joined
#print axioms joinedProgram
#print axioms program_length
#print axioms loop_length
#print axioms joined_length
#print axioms rawTicks
#print axioms portWords
#print axioms target
#print axioms ticks
#print axioms fuel
#print axioms jointFuel
#print axioms physical
#print axioms Visit.load
#print axioms Chain.reverse
#print axioms Chain.edge
#print axioms Emit.grow
#print axioms instruction_count
#print axioms first_step
#print axioms release
#print axioms full
#print axioms one_row
#print axioms zero_cut
#print axioms unequal_indices

end CVPRelease.SpineRise
