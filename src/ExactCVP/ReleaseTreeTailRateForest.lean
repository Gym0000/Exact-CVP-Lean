import ExactCVP.ReleaseTreeTailRateVisit

/-!
# Running the repeated forest without a clean suffix

The original guard, body, back edge and final exit are composed at the
original price. The code is independent of the numerical bounds. The
initial arithmetic block has a fixed execution prefix, and the later
random calls stop at their respective live returns.
-/

namespace CVPRelease.TreeTailRate

open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured (SameOutside)
open RSA.RAM.Lib (rg PrefixIn)
open RSA.RAM.Lib.Compose
open ForestLoop (Batch cursor Sites donePC header skip fee finalFee)
open FreshForest (Ports Shared reserve bound law)
open EndLeaf (Request)
open FlagImage (Local Stage)
open GDD.Prob (iidList)

variable {D c left step pc dest b : ℕ} {t : Batch} {q : Request t.d t.r D c}
    {mode : Bool} {p : Ports} {old : Memory} {xs : List t.Row} {s z : State} {P : Program}

/-- A branch leaves every data word unchanged. -/
theorem Running.move (h : Running t old step pc left xs s)
    (loc : z.pc = dest) (live : z.halted = false) (mem : z.mem = s.mem) :
    Running t old step dest left xs z := by
  have eq : cursor z = cursor s := by simp only [cursor,mem]
  refine ⟨loc,live,h.high,?_,?_,?_,?_,h.count,h.room,eq.symm ▸ h.low,eq.symm ▸ h.top⟩
  · rw [eq,mem]; exact h.header
  · rw [mem]; exact h.control
  · rw [mem]; exact h.frame
  · rw [eq,mem]; exact h.tail

theorem Running.test (h : Running t old step pc left xs s)
    (site : Sites P (FreshForest.code mode) pc) :
    ∃ y, Local P s y (ForestLoop.header t pc) ∧
      Running t old step (if 0 < left then pc+2 else pc+1) left xs y := by
  obtain ⟨y,mv,mem,loc⟩ := SmallDispatch.branch 119 (by decide) h.control.remaining
    (Nat.size_le_size h.count) h.live (H := P) (target := pc+2) (by rw [h.pc_eq]; exact site.test)
  rw [h.pc_eq] at loc
  exact ⟨y,mv,h.move loc mv.live mem⟩

theorem Running.jump (h : Running t old step pc left xs s)
    (site : P[pc]? = some (.jmpPos 113 dest)) :
    ∃ y, Local P s y (skip t step dest) ∧ Running t old step dest left xs y := by
  have pos : 0 < cursor s := (by decide : 0 < 265).trans_le (h.high.trans h.base)
  rw [← h.pc_eq] at site
  obtain ⟨y,mv,mem,loc⟩ := SmallDispatch.branch 113 (by decide) h.header.free
    (Nat.size_le_size h.upper) h.live site
  rw [ite_eq_left pos] at loc
  exact ⟨y,mv,h.move loc mv.live mem⟩

theorem Running.visit (h : Running t old (reserve t q) pc (left+1) xs s)
    (src : Shared mode t p q old) (site : Sites P (FreshForest.code mode) pc) :
    ∃ μ, Stage P s (fee t (reserve t q) (bound mode t q p (pc+2)) pc) (law t q)
      (fun ys => Running t old (reserve t q) pc left (xs++ys)) μ := by
  obtain ⟨a,test,entry⟩ := h.test site
  rw [ite_eq_left (Nat.succ_pos _)] at entry
  obtain ⟨_,one⟩ := entry.body src site.visit
  have back : ∃ μ, Stage P a (bound mode t q p (pc+2) + skip t (reserve t q) pc)
      ((law t q).map id) (fun ys => Running t old (reserve t q) pc left (xs++ys)) μ := by
    exact one.next id (fun _ _ ret => ret.jump site.again)
  rw [PMF.map_id] at back
  obtain ⟨_,paid⟩ := back
  exact paid.before test

theorem Running.close (h : Running t old step pc 0 xs s)
    (site : Sites P (FreshForest.code mode) pc) :
    ∃ y, Local P s y (finalFee t step pc (FreshForest.code mode)) ∧
      Running t old step (donePC (FreshForest.code mode) pc) 0 xs y := by
  obtain ⟨_,test,entry⟩ := h.test site
  rw [ite_eq_right (by decide)] at entry
  obtain ⟨y,leave,done⟩ := entry.jump site.leave
  exact ⟨y,test.join leave,done⟩

/-- The exact repeated price and iid flattening law hold for any batch,
including one whose count is zero. -/
theorem loop (src : Shared mode t p q old)
    (site : Guest.Placed P pc (ForestLoop.code (FreshForest.code mode) pc))
    (entry : Running t old (reserve t q) pc t.count [] s) :
    ∃ μ, Stage P s (ForestLoop.cost t (reserve t q) (bound mode t q p (pc+2)) pc
      (FreshForest.code mode)) ((iidList (law t q) t.count).map List.flatten)
      (Running t old (reserve t q) (donePC (FreshForest.code mode) pc) 0) μ := by
  have loc := ForestLoop.sites site
  exact PaidFold.forest P (law t q) t.count (fee t (reserve t q) (bound mode t q p (pc+2)) pc)
    (finalFee t (reserve t q) pc (FreshForest.code mode)) (Running t old (reserve t q) pc)
    (Running t old (reserve t q) (donePC (FreshForest.code mode) pc) 0)
    (fun _ _ h => h.close loc) (fun _ _ _ h => h.visit src loc) s entry

/-- Only the low scratch bank and the allocated part of the heap can
differ on return. The shared descriptors at 140 through 159 are protected. -/
def footprint (base stop : ℕ) := (rg 0 257 \ rg 140 20) ∪ rg base (stop-base)

theorem Running.frame_out (h : Running t old step pc left xs s) :
    SameOutside (footprint t.base (cursor s)) old s.mem := by
  intro i outside
  simp only [footprint,Finset.mem_union,Finset.mem_sdiff,mem_rg] at outside
  by_cases low : i ≤ 256
  · exact h.frame.fixed i (by omega) (by omega)
  by_cases before : i < t.base
  · exact h.frame.old i (by omega) before
  exact h.tail i (by omega)

variable {x : ForestArgs.Args} {u : Request x.d x.tail D c}

theorem boot (valid : x.Valid) (high : 265 ≤ x.f) (step : ℕ)
    (r : ForestArgs.Returned P s x z) :
    Local P s z (ForestArgs.timeBudget x s.pc) ∧
    Running (Batch.fromArgs x) s.mem step (s.pc+87) x.reps [] z := by
  have data := r.result.toHeader
  have ptr : cursor z = x.frontier := by rw [cursor,data.free,Int.toNat_natCast]
  have mem : z ∈ (run P (ForestArgs.ticks x) s).support := by rw [r.law]; simp
  have time := Nat.le_of_add_le_add_left ((PublicCopy.live_ticks mem r.live).trans r.time)
  refine ⟨⟨⟨_,time,r.law⟩,r.time,r.live⟩,r.pc,r.live,high,
    ⟨data.split,data.suffix,data.inner,data.records,data.limit,ptr.symm ▸ data.free⟩,
    AppendRoots.Controller.empty (by change 256 < x.f; omega) data.used data.base data.remaining,
    ⟨fun i lo hi => r.frame i (by rw [ForestArgs.mem_writes]; omega),
      fun i hi _ => r.high i hi⟩,?_,le_rfl,?_,?_,?_⟩
  · intro i late
    have floor : x.f ≤ cursor z := by rw [ptr]; exact Nat.le_add_right ..
    exact r.high i (by omega)
  · rw [List.length_nil,zero_add]; exact le_rfl
  · rw [Batch.start_eq x valid,ptr]
  · rw [Batch.start_eq x valid,ptr]; exact Nat.le_add_right ..

/-- The same image and price as `FreshForest.run`. The supplied suffix
may contain arbitrary words and is preserved beyond the returned frontier. -/
theorem placed_forest (valid : x.Valid) (high : 265 ≤ x.f) (input : ForestArgs.Input x s.mem)
    (src : Shared mode (Batch.fromArgs x) p u s.mem) (live : s.halted = false)
    (site : Guest.Placed P s.pc (FreshForest.program mode s.pc)) :
    let t := Batch.fromArgs x
    let endAt := s.pc + (FreshForest.program mode s.pc).length
    Runs (ForestArgs.window x) ForestArgs.text s.mem (ForestArgs.ticks x)
      ForestArgs.writes (ForestArgs.Live x) ∧
    PrefixIn ForestArgs.text s.mem (ForestArgs.ticks x) ForestArgs.writes ∧
    ∃ μ, Stage P s (FreshForest.cost mode x p u s.pc)
      ((iidList (law t u) x.reps).map List.flatten)
      (Running t s.mem (reserve t u) endAt 0) μ ∧
      μ.map (fun y => AppendRoots.readback t.n y.state.mem) =
        (iidList (law t u) x.reps).map List.flatten := by
  intro t endAt
  unfold FreshForest.program ForestLoop.program at site
  obtain ⟨a,r⟩ := ForestArgs.placed (Compile.placed_left site) live valid input
  obtain ⟨setup,entry⟩ := boot valid high (reserve t u) r
  have body := Compile.placed_right site
  rw [ForestArgs.image_length] at body
  obtain ⟨_,forest⟩ := loop src body entry
  obtain ⟨μ,all⟩ := forest.before setup
  have endEq : endAt = donePC (FreshForest.code mode) (s.pc+87) := ForestLoop.program_length ..
  rw [endEq]
  refine ⟨ForestArgs.raw_runs valid input,r.pre,μ,all,?_⟩
  change _ = (iidList (law t u) t.count).map List.flatten
  rw [← all.law,PMF.map,PMF.map]
  exact CVPRelease.Flow.bind_on fun e he => congrArg PMF.pure (all.post e he).1.control.read

#print axioms ForestArgs.text
#print axioms FreshForest.program
#print axioms Running.visit
#print axioms Running.frame_out
#print axioms loop
#print axioms placed_forest

end CVPRelease.TreeTailRate
