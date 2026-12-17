import ExactCVP.ReleaseTreeTailRateBoundary

/-! # A nonempty reader and a dirty heap at rank zero -/

namespace CVPRelease.TreeTailRate.Boundary

open LinftySVP.Algorithm (Memory Program init)
open ForestLoop (Batch cursor)
open FreshForest (args reserve Shared)
open TreeHead.Boundary (empty empty_count empty_valid counters)
open FlagImage (Stage)
open GDD.Prob (iidList)

/-- Both choices of repetition rule have 96 calls in this small instance. -/
def exampleArgs (aux : Bool) : ForestArgs.Args := ⟨1,0,0,0,0,0,265,aux⟩

theorem example_counts (aux : Bool) :
    let x := exampleArgs aux
    x.reps = 96 ∧ x.arrivals = 16 ∧ x.cap = 16 ∧ volume x.reps x.arrivals x.cap = 3168 := by
  cases aux <;> decide

theorem example_inputs (aux : Bool) : Inputs (exampleArgs aux) empty 3 15 :=
  ⟨show 1 ≤ 15 by decide,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,
    show (265:ℕ).size ≤ 15 by decide,by decide,empty_count.le⟩

private theorem allocation (t : Batch) (q : EndLeaf.Request t.d t.r 0 0)
    (d : t.d = 0) (n : t.n = 0) (j : t.j = 0) (len : q.reader.count = 15)
    (k : t.k = 16) (cap : t.cap = 16) (count : t.count = 96) (base : t.base = 265) :
    reserve t q = 972 ∧ t.last (reserve t q) = 93577 := by
  have eq : reserve t q = 972 := by
    rw [FreshForest.reserve,len,n,d,k,cap,j]
    simp only [Nat.mul_zero,Nat.zero_mul]
    decide
  rw [eq,Batch.last,Batch.start,n,count,base,Nat.mul_zero]
  decide

theorem example_end (aux : Bool) :
    let t := Batch.fromArgs (exampleArgs aux)
    reserve t empty = 972 ∧ t.last (reserve t empty) = 93577 := by
  intro t
  obtain ⟨count,k,cap,_⟩ := example_counts aux
  exact allocation t empty rfl rfl rfl empty_count k cap count rfl

/-- Install just the argument words and the shared nonempty reader. All
words at or above the base retain their arbitrary incoming values. -/
theorem dirty_input (aux mode : Bool) (old : Memory) :
    let x := exampleArgs aux
    ∃ m, ForestArgs.Input x m ∧ Shared mode (Batch.fromArgs x) ports empty m ∧
      ∀ i ≥ 265, m i = old i := by
  intro x
  let t := Batch.fromArgs x
  let first := ForestArgs.Boundary.start x old
  obtain ⟨m,entry,chart,frame⟩ := TreeHead.Cached.packed_input (counters 0) empty first.mem
    (b := 258) (by decide) empty_valid
  have saved (i : ℕ) (lo : 140 ≤ i) (hi : i ≤ 147) : m i = first.mem i :=
    frame i (by rw [TreeHead.mem_registers]; omega) (.inl (show i < 258 by omega))
  have before := ForestArgs.Boundary.ports x old
  have input : ForestArgs.Input x m := by
    constructor <;> rw [saved _ (by decide) (by decide)]
    exacts [before.rank,before.current,before.depth,before.exponent,before.index,
      before.confidence,before.pointer,before.mode]
  have v := entry.valid
  have fit := entry.fit
  have reg := entry.regs
  have shared : Shared mode t ports empty m := by
    refine ⟨⟨v.level,v.full,v.positive,v.original⟩,
      ⟨fit.high,fit.sumsHigh,fit.tableHigh,fit.rowsHigh,fit.qsHigh,fit.sums,fit.records,
        fit.rows,fit.pairs⟩,
      ⟨reg.children,reg.sums,reg.table,reg.rank,reg.orig,reg.rows,reg.cut,reg.pairs,reg.stride⟩,
      entry.sums,entry.records,entry.pairs,?_⟩
    unfold FreshForest.Chart
    split
    · exact ⟨chart.high,chart.room,chart.lines,chart.targets⟩
    · refine ⟨show 259 + 0 ≤ 265 by decide,?_,.inl rfl⟩
      have nil : empty.base.leaf.problem.rows = [] :=
        List.eq_nil_of_length_eq_zero empty.base.leaf.problem.rows_length
      change RSA.RAM.Lib.WordsAt m ports.rows empty.base.leaf.problem.rows
      rw [nil]
      exact fun i => Fin.elim0 i
  refine ⟨m,input,shared,fun i hi => ?_⟩
  exact (frame i (by rw [TreeHead.mem_registers]; omega) (.inr hi)).trans
    (ForestArgs.Boundary.untouched x old i (by omega))

def host (mode : Bool) (tail : Program) : Program :=
  [.halt,.halt,.halt] ++ (FreshForest.program mode 3 ++ tail)

theorem host_at (mode : Bool) (tail : Program) :
    Guest.Placed (host mode tail) 3 (FreshForest.program mode 3) := by
  intro i hi
  rw [host,List.getElem?_append_right (by simp),show
    3+i-([.halt,.halt,.halt] : Program).length = i by simp,List.getElem?_append_left hi]

/-- Actual execution from an arbitrary initial clock, peak and dirty high
memory. The caller can put an arbitrary continuation at the return site. -/
theorem dirty_forest (aux mode : Bool) (old : Memory) (tail : Program) (clock peak : ℕ) :
    let x := exampleArgs aux
    let t := Batch.fromArgs x
    let answer := (iidList (FreshForest.law t empty) 96).map List.flatten
    ∃ m, (∀ i ≥ 265, m i = old i) ∧
      let s := {init m with pc := 3, time := clock, peak := peak}
      ∃ μ, Stage (host mode tail) s (FreshForest.cost mode x ports empty 3) answer
        (Running t m (reserve t empty) (3+(FreshForest.program mode 3).length) 0) μ ∧
        μ.map (fun y => AppendRoots.readback 0 y.state.mem) = answer ∧
        ∀ y ∈ μ.support, y.state.mem 119 = 0 ∧ cursor y.state ≤ 93577 ∧
          y.state.mem 93577 = old 93577 := by
  intro x t answer
  obtain ⟨m,input,shared,keep⟩ := dirty_input aux mode old
  refine ⟨m,keep,?_⟩
  intro s
  have valid : x.Valid := ⟨show 0 < 1 by decide,show 15*0 ≤ 0 by decide⟩
  obtain ⟨_,_,μ,run,read⟩ := placed_forest (s := s) valid (show 265 ≤ 265 by decide)
    input shared rfl (host_at mode tail)
  have reps : x.reps = 96 := (example_counts aux).1
  change Stage _ _ _ ((iidList (FreshForest.law t empty) x.reps).map List.flatten) _ _ at run
  rw [reps] at run
  rw [(example_counts aux).1] at read
  refine ⟨μ,run,read,?_⟩
  intro y hy
  have out := (run.post y hy).1
  have top : cursor y.state ≤ 93577 := out.upper.trans_eq (example_end aux).2
  exact ⟨out.control.remaining,top,(out.tail _ top).trans (keep _ (by decide))⟩

#print axioms exampleArgs
#print axioms example_inputs
#print axioms host
#print axioms example_counts
#print axioms example_end
#print axioms dirty_input
#print axioms dirty_forest

end CVPRelease.TreeTailRate.Boundary
