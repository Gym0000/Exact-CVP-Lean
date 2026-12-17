import ExactCVP.ReleaseFreshBridge

/-! # One new matrix, independent marks and routes, and the actual root append -/
noncomputable section
namespace CVPRelease.FreshForest
open LinftySVP.Algorithm (Memory State Program)
open ForestLoop (Batch cursor Turn Ready Frame Single)
open TreeHead (Args)
open EndLeaf (Request)
open CVP.BinaryFiber (Maps)
open FlagImage (Stage)
open GDD.Prob (iidList)
open CVP.Poisson (uniform)
variable {D c : ℕ}

/-- The kernel for a fixed matrix. The shared rows are not regenerated
for each arrival, and the routing words are fresh even if a row repeats. -/
def given (t : Batch) (q : Request t.d t.r D c) (M : Maps (15*t.d) t.r) :=
  (iidList ((uniform (Front.Bits q.reader.count)).map (q.reader.read M)) t.k).bind
    fun marks => (SplitPaths.routeWords t.j t.k).map (SplitPaths.collect M t.j t.cap marks)

def law (t : Batch) (q : Request t.d t.r D c) :=
  (uniform (Maps (15*t.d) t.r)).bind (given t q)

def tailPrice (mode : Bool) (t : Batch) (q : Request t.d t.r D c) (a : Args) (pc : ℕ) :=
  Finset.univ.sup fun M => TreeAppend.budget (job mode t a q pc M) (edge t a)

def amount (mode : Bool) (t : Batch) (q : Request t.d t.r D c) (b : Ports)
    (pc f used left : ℕ) :=
  let a := args t b f used left
  prepareTime (t:=t) mode a q pc + tailPrice mode t q a pc

def bound (mode : Bool) (t : Batch) (q : Request t.d t.r D c) (b : Ports) (pc : ℕ) :=
  (Finset.range (t.last (reserve t q)+1)).sup fun f =>
    (Finset.range (t.slots+1)).sup fun used =>
      (Finset.range (t.count+1)).sup (amount mode t q b pc f used)

variable {t : Batch} {b : Ports} {q : Request t.d t.r D c} {mode : Bool}
    {old : Memory} {s v z : State} {left step pc : ℕ} {xs ys : List t.Row}
    {P : Program} {M : Maps (15*t.d) t.r}

theorem price_le (h : Ready t old (reserve t q) left xs s) (b : Ports) (mode : Bool) (pc : ℕ) :
    amount mode t q b pc (cursor s) xs.length left ≤ bound mode t q b pc := by
  have le : xs.length ≤ t.slots := Nat.le_of_add_right_le h.room
  refine le_trans ?_ (Finset.le_sup (f:=fun f => (Finset.range (t.slots+1)).sup fun used =>
    (Finset.range (t.count+1)).sup (amount mode t q b pc f used))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h.upper)))
  refine le_trans ?_ (Finset.le_sup (f:=fun used =>
    (Finset.range (t.count+1)).sup (amount mode t q b pc (cursor s) used))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le le)))
  exact Finset.le_sup (f:=amount mode t q b pc (cursor s) xs.length)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h.count))

theorem second (state : Ready t old (reserve t q) (left+1) xs s)
    (out : Out mode t (args t b (cursor s) xs.length (left+1)) q s M v)
    (site : Guest.Placed P v.pc (TreeAppend.image v.pc)) :
    let a := args t b (cursor s) xs.length (left+1)
    ∃ μ, Stage P v (tailPrice mode t q a s.pc) (given t q M)
      (fun ys z => z.pc = s.pc+(code mode s.pc).length ∧ Turn t (reserve t q) left xs s ys z) μ := by
  intro a
  have high : 265 ≤ a.p := state.positive
  have jobpc : v.pc = (job mode t a q s.pc M).pc := by
    rw [out.pc,job,LeafPorts.job,Nat.add_assoc]
  obtain ⟨μ,run,_⟩ := TreeAppend.stage out.valid (space high) out.entry (out.reserveOld state)
    (out.clean state.clean) jobpc out.live site
  have le : TreeAppend.budget (job mode t a q s.pc M) (edge t a) ≤ tailPrice mode t q a s.pc :=
    Finset.le_sup (f:=fun N => TreeAppend.budget (job mode t a q s.pc N) (edge t a))
      (Finset.mem_univ M)
  have stage := SearchFork.weaken run le
  refine ⟨μ,stage.segment,stage.law,?_⟩
  intro y hy
  obtain ⟨ret,time⟩ := stage.post y hy
  have prior : t.base ≤ cursor s := (Nat.le_add_right ..).trans state.low
  exact ⟨appended prior out ret,time⟩

theorem single (src : Shared mode t b q old) (P : Program) (pc : ℕ) :
    Single P t old (reserve t q) (bound mode t q b (pc+2)) pc (code mode) (law t q) := by
  intro left xs s start site
  obtain ⟨loc,h⟩ := start
  rw [← loc] at site
  unfold code at site
  obtain ⟨ν,first⟩ := execute src h (Compile.placed_left site)
  have rest := Compile.placed_right site
  rw [pre_length] at rest
  let a := args t b (cursor s) xs.length (left+1)
  have total : ∃ μ, Stage P s (amount mode t q b s.pc (cursor s) xs.length (left+1))
      (law t q)
      (fun ys z => z.pc = s.pc+(code mode s.pc).length ∧ Turn t (reserve t q) left xs s ys z) μ := by
    refine first.follow (given t q) ?_
    intro y _ out
    exact second h out (by rw [out.pc]; exact rest)
  obtain ⟨μ,run⟩ := total
  rw [loc] at run
  exact ⟨μ,SearchFork.weaken run (price_le h b mode (pc+2))⟩

#print axioms price_le
#print axioms second
#print axioms single
end CVPRelease.FreshForest
