import ExactCVP.ReleaseFuelRateReserve

/-! # Specializations at the original wire length and the driver law -/
namespace CVPRelease.FuelRate

open LinftySVP.Algorithm (Program State Memory run)
open CVP.Parameters (Schedule Cost Fits HasRate alpha cold hot labels table)
open InputBounds (W)
open ForestInput (moving raw)
open Spec (Basis Coeff cvpBits)
open GridSolve (decode)
open ActualTags (queries tolerance)
open Finset (range)

variable {m n P f g N : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {st : CVPBase.LLLState m n} {S H : Program} {U : Cost} {sch : Schedule}
  {us xs : List (Coeff n)} {u r : Grid.Width} {s : State}
  {site : Site} {tags : Tags n} {sites : ℕ → Site} {roots : ℕ → List (Coeff n)}
  {F : ℕ → ℕ} {z x : ℕ → State} {ticks : ℕ → ℕ} {hosts : ℕ → Program}

/-- Use the saved cold pair and the saved label count in the actual
three-instruction tolerance fragment. This separate caller cost goes in
the gap if the fragment is used between invocations. -/
theorem tolerance_ports (ind : LinearIndependent ℚ B.col)
    (state : st ∈ (Greedy.law B (Driver.rounds n) S U).support)
    (first : u ∈ scales st.basis (cold sch n))
    {v : Memory} (tag : v 122 = (labels sch n : ℤ)) (pair : GridRAM.PairAt v 132 u) :
    let L := (cvpBits B t).length
    let δ := tolerance sch n (decode u)
    let width := GridArgs.toleranceWidth n u.1.size u.2.size
    width ≤ n + 2 * W L + 1 ∧
    RSA.RAM.Lib.Compose.Runs (GridArgs.window width) GridArgs.toleranceText v 3
      GridArgs.toleranceWrites (fun y => GridArgs.Tolerance sch n u.1 u.2 y ∧
      y 134 = ((labels sch n * u.1 : ℕ) : ℤ) ∧ y 135 = (u.2 : ℤ) ∧
      0 < y 135 ∧ GridArgs.ratioAt y 134 = δ ∧
      (y 134).natAbs.size ≤ W L ∧ (y 135).natAbs.size ≤ W L ∧
      δ.num.natAbs.size ≤ W L ∧ δ.den.size ≤ W L) := by
  intro L δ width
  have h := (InputBounds.of_support ind t state).toBeforeTables
  obtain ⟨a,b,p,q,_⟩ := actual_pair h (List.mem_filter.mp first).1
  refine ⟨by unfold width GridArgs.toleranceWidth L; omega,?_⟩
  obtain ⟨y,path,out⟩ := GridArgs.tolerance_exact tag pair a b
  exact path.runs ⟨out,handoff h first out⟩

theorem cold_call (ok : Regime.Valid sch n) (ind : LinearIndependent ℚ B.col)
    (state : st ∈ (Greedy.law B (Driver.rounds n) S U).support)
    (first : u ∈ scales st.basis (cold sch n))
    (move : us ∈ (moving st.basis RecPlan.fair (NetCall.service S U) sch 4).support)
    (draw : xs ∈ (raw st.basis t (decode u) RecPlan.fair (cold sch n) (n-labels sch n) 4).support)
    (load : Loaded (direct site st.basis t sch us xs u) s)
    (here : Guest.Placed H s.pc (ListFuel.program s.pc))
    (pc : site.pc.size ≤ P) (src : site.p.size ≤ P) (base : site.plan.free.size ≤ f) :
    let L := (cvpBits B t).length
    let c := direct site st.basis t sch us xs u
    let ans := ListProgram.finish st.basis t (decode u) 0 (cold sch n) (n-labels sch n) 4 (us,xs)
    Issued c L ∧ ∃ z k, Return c H s z k (oneBits n L c.a c.d P f) (directPrice sch n L P f) ∧
      TrimRAM.readRows n z.mem = ans ∧ z.mem 41 = (ans.length : ℤ) ∧
      z.mem 218 = (c.dest : ℤ) ∧ z.mem 248 = (c.endAt : ℤ) := by
  intro L c ans
  have data := cold_issued ok (InputBounds.of_support ind t state).toBeforeTables
    first move draw site
  obtain ⟨z,k,ret⟩ := single data load here pc src base
  have eq : c.result = ans := direct_result ..
  exact ⟨data,z,k,ret,ret.path.out.rows.trans eq,
    ret.path.out.count.trans (congrArg (fun l : List (Coeff n) => (l.length : ℤ)) eq),
    ret.path.out.address,ret.path.out.next⟩

/-- Both choices of side use the unreduced hot words and the same
unreduced cold tolerance. The common denominator uses the chosen query. -/
theorem hot_call (ok : Regime.Valid sch n) (ind : LinearIndependent ℚ B.col)
    (state : st ∈ (Greedy.law B (Driver.rounds n) S U).support)
    (first : u ∈ scales st.basis (cold sch n)) (second : r ∈ scales st.basis (hot sch n))
    (w : Fin n → Bool) (right : Bool)
    (move : us ∈ (moving st.basis RecPlan.fair (NetCall.service S U) sch 4).support)
    (draw : xs ∈ (raw st.basis (query st.basis t w right) (decode r)
      RecPlan.fair (hot sch n) (table n) 4).support)
    (load : Loaded (warm site st.basis t sch us xs u r w right) s)
    (here : Guest.Placed H s.pc (ListFuel.program s.pc))
    (pc : site.pc.size ≤ P) (src : site.p.size ≤ P) (base : site.plan.free.size ≤ f) :
    let L := (cvpBits B t).length
    let c := warm site st.basis t sch us xs u r w right
    let ans := ListProgram.finish st.basis (query st.basis t w right) (decode r)
      (tolerance sch n (decode u)) (hot sch n) (table n) 4 (us,xs)
    Issued c L ∧ ∃ z k, Return c H s z k (oneBits n L c.a c.d P f) (hotPrice sch n L P f) ∧
      TrimRAM.readRows n z.mem = ans ∧ z.mem 41 = (ans.length : ℤ) ∧
      z.mem 218 = (c.dest : ℤ) ∧ z.mem 248 = (c.endAt : ℤ) := by
  intro L c ans
  have data := hot_issued ok (InputBounds.of_support ind t state).toBeforeTables
    first second w right move draw site
  obtain ⟨z,k,ret⟩ := single data load here pc src base
  have eq : c.result = ans := warm_result ..
  exact ⟨data,z,k,ret,ret.path.out.rows.trans eq,
    ret.path.out.count.trans (congrArg (fun l : List (Coeff n) => (l.length : ℤ)) eq),
    ret.path.out.address,ret.path.out.next⟩

/-- All evaluations occur at the original rank and original CVP wire
length. The output address, list length and cursor are conclusions. -/
structure GridExecution (A : Basis m n) (t : Fin m → ℚ) (sch : Schedule)
    (us : List (Coeff n)) (tags : Tags n) (sites : ℕ → Site) (roots : ℕ → List (Coeff n))
    (L P f g N : ℕ) (F : ℕ → ℕ) (hosts : ℕ → Program) (x z : ℕ → State)
    (ticks : ℕ → ℕ) : Prop where
  scan : Scan A t sch us tags sites roots N
  allocation : Allocation (calls A t sch us tags sites roots) F N P f g
  physical : Physical sch n L (placement sch n L P f g) f (growth sch n L g)
    (calls A t sch us tags sites roots) F N hosts x z ticks

namespace GridExecution

variable {A : Basis m n} {L : ℕ}
    (h : GridExecution A t sch us tags sites roots L P f g N F hosts x z ticks)
include h

theorem read {i : ℕ} (hi : i < N) :
    let c := calls A t sch us tags sites roots i
    let w := originalBits sch n L P f g
    let out := Slot.value A t sch us (roots i) (turn A sch tags i)
    Return c (hosts i) (x i) (z i) (ticks i) w (c.weight * unit w) ∧
    ((z i).mem 248).toNat.size ≤ w ∧ ((z i).mem 218).toNat.size ≤ w ∧
    ((z i).mem 41).toNat.size ≤ w ∧
    c.limit = c.endAt ∧ RSA.RAM.Lib.WordsAt (z i).mem c.p (Spec.basisFields A) ∧
    Arrays c (z i).mem ∧ (z i).pc = (x i).pc+790 ∧
    TrimRAM.readRows n (z i).mem = out ∧ (z i).mem 41 = (out.length : ℤ) ∧
    Edge.TableAt (z i).mem ((z i).mem 218).toNat out.get ∧
    ((z i).mem 218).toNat + out.length*n ≤ ((z i).mem 248).toNat := by
  intro c w out
  obtain ⟨ret,b248,b218,b41,_⟩ := h.physical.returned hi
  have source := h.allocation.source i hi
  unfold w originalBits
  rw [Moves.bits_eq]
  exact ⟨ret,b248,b218,b41,c.limit_eq source,ret.path.fields source,ret.path.arrays,
    ret.path.pc,h.physical.values hi⟩

theorem prefix_cost {j : ℕ} (le : j ≤ N) :
    let C := calls A t sch us tags sites roots
    (∑ i ∈ range j, ticks i) ≤ ∑ i ∈ range j, elapsed x z i ∧
    (∑ i ∈ range j, elapsed x z i) ≤ ∑ i ∈ range j, (C i).price ∧
    (∑ i ∈ range j, (C i).price) ≤ originalPrice sch n L P f g ∧
    (F j).size ≤ originalBits sch n L P f g := by
  intro C
  obtain ⟨fuel,time,first,last,_,cursor⟩ := h.physical.sums le
  unfold originalPrice originalBits
  rw [Moves.bits_eq]
  exact ⟨fuel,time,first.trans last,cursor⟩

theorem with_gaps (extra : ℕ → ℕ) {E : ℕ} (bound : (∑ i ∈ range N, extra i) ≤ E)
    {j : ℕ} (le : j ≤ N) :
    (∑ i ∈ range j, (ticks i + extra i)) ≤ ∑ i ∈ range j, (elapsed x z i + extra i) ∧
    (∑ i ∈ range j, (elapsed x z i + extra i)) ≤ originalPrice sch n L P f g + E := by
  unfold originalPrice originalBits
  rw [Moves.bits_eq]
  exact h.physical.gaps extra bound le

end GridExecution

/-- The real list caller at all scheduled original-grid inputs. The
prefix length may be the complete number of slots or any smaller value.
All placement hypotheses concern preexisting input arrays and addresses. -/
theorem grid_schedule (ok : Regime.Valid sch n) (ind : LinearIndependent ℚ B.col)
    (state : st ∈ (Greedy.law B (Driver.rounds n) S U).support)
    (move : us ∈ (moving st.basis RecPlan.fair (NetCall.service S U) sch 4).support)
    (scan : Scan st.basis t sch us tags sites roots N)
    (allocation : Allocation (calls st.basis t sch us tags sites roots) F N P f g)
    (load : ∀ i < N, Loaded (calls st.basis t sch us tags sites roots i) (x i))
    (here : ∀ i < N, Guest.Placed (hosts i) (x i).pc (ListFuel.program (x i).pc)) :
    ∃ z ticks, GridExecution st.basis t sch us tags sites roots (cvpBits B t).length
      P f g N F hosts x z ticks := by
  have data := scan.inventory ok (InputBounds.of_support ind t state).toBeforeTables move
  obtain ⟨z,ticks,phys⟩ := allocation.physical data load here
  exact ⟨z,ticks,scan,allocation,phys⟩

#print axioms tolerance_ports
#print axioms cold_call
#print axioms hot_call
#print axioms GridExecution.read
#print axioms GridExecution.prefix_cost
#print axioms GridExecution.with_gaps
#print axioms grid_schedule

end CVPRelease.FuelRate
