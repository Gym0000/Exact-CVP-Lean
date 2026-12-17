import ExactCVP.ReleaseVacantRateLists

/-! # Placed execution with the original physical program and law -/

namespace CVPRelease.VacantRate
open ForestArgs (Args rowWords)
open ForestLoop (Batch Ready AtPC cursor)
open VacantForest (reserve cost)
open LinftySVP.Algorithm (Program State run)
open LinftySVP.Algorithm.Structured (SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagImage (Local Stage)
open CVPRelease.Flow (Exit)

variable {x : Args} {b : ℕ} {P : Program} {s z : State}

/-- Keep the initializer's fixed text and exact write frame. The root slots
between the incoming pointer and the computed frontier can be dirty. -/
theorem setup_run (valid : x.Valid) (high : 265 ≤ x.f) (input : ForestArgs.Input x s.mem)
    (tail : Guest.Clean x.frontier s.mem) (live : s.halted = false)
    (site : Guest.Placed P s.pc (ForestArgs.image s.pc)) :
    let t := Batch.fromArgs x
    ∃ u, ForestArgs.Returned P s x u ∧
      Runs (ForestArgs.window x) ForestArgs.text s.mem (ForestArgs.ticks x) ForestArgs.writes
        (fun m => m = u.mem ∧ ForestArgs.Live x m) ∧
      PrefixIn ForestArgs.text s.mem (ForestArgs.ticks x) ForestArgs.writes ∧
      SameOutside ForestArgs.writes s.mem u.mem ∧
      Local P s u (ForestArgs.timeBudget x s.pc) ∧
      AtPC t s.mem (reserve t) (s.pc+87) x.reps [] u := by
  intro t
  obtain ⟨u,r⟩ := ForestArgs.placed site live valid input
  have clean : Guest.Clean x.frontier u.mem := by
    intro i hi
    have le := x.front_le.trans hi
    exact (r.high i (by omega)).trans (tail i hi)
  have h := Ready.boot x valid high r.result.toHeader clean r.live (reserve t)
  have path : u ∈ (run P (ForestArgs.ticks x) s).support := by rw [r.law]; simp
  have ticks := Nat.le_of_add_le_add_left ((PublicCopy.live_ticks path r.live).trans r.time)
  refine ⟨u,r,⟨_,_,r.steps,le_rfl,⟨rfl,r.result⟩,r.frame,r.pre⟩,r.pre,r.frame,
    ⟨⟨_,ticks,r.law⟩,r.time,r.live⟩,r.pc,h.live,h.high,h.header,h.control,
    ⟨?_,?_⟩,h.clean,h.count,h.room,h.low,h.top⟩
  · exact fun i lo hi => r.frame i (by rw [ForestArgs.mem_writes]; omega)
  · exact fun i lo _ => r.high i lo

/-- The actual single-site loop. Zero marks use the existing clean tail
starting after the concatenation. No earlier workspace is required. -/
theorem launch (valid : x.Valid) (high : 265 ≤ x.f) (input : ForestArgs.Input x s.mem)
    (tail : Guest.Clean x.frontier s.mem) (zero : s.mem 150 = 0) (live : s.halted = false)
    (site : Guest.Placed P s.pc (VacantForest.code s.pc)) :
    let t := Batch.fromArgs x
    ∃ μ, Stage P s (cost x P.length s.pc) (answer x)
      (AtPC t s.mem (reserve t) (s.pc+1281) 0) μ := by
  intro t
  rw [← VacantForest.length s.pc, VacantForest.code, ForestLoop.program_length]
  unfold VacantForest.code ForestLoop.program at site
  obtain ⟨u,_,_,_,_,setup,entry⟩ := setup_run valid high input tail live (Compile.placed_left site)
  have loop := Compile.placed_right site
  rw [ForestArgs.image_length] at loop
  obtain ⟨μ,body,_⟩ := ForestLoop.execute loop (VacantForest.single P t s.mem (s.pc+87) zero) entry
  exact body.before setup

/-- State, physical storage, chronological list and the extent of the
reservation are all for the same outcome. -/
structure Returned (x : Args) (b : ℕ) (s : State) (xs : Rows x) (z : State) : Prop where
  atPC : AtPC (Batch.fromArgs x) s.mem (reserve (Batch.fromArgs x)) (s.pc+1281) 0 xs z
  low : x.frontier ≤ cursor z
  upper : cursor z ≤ x.f + Capacity b
  bits : (cursor z).size ≤ 27*scale b+1
  read : AppendRoots.readback (Batch.fromArgs x).n z.mem = xs
  stored : z.mem 117 = (xs.length : ℤ)
  count : xs.length ≤ x.reps*x.cap
  length : xs.length < Capacity b
  countBits : xs.length.size ≤ 23*scale b
  words : (rowWords xs).length = xs.length*x.l
  space : x.f + (rowWords xs).length ≤ x.frontier
  cells : (rowWords xs).length < Capacity b
  zeros : ∀ v ∈ xs, v = 0

theorem returned (h : Bounds x b) (valid : x.Valid) {xs : Rows x}
    (hx : xs ∈ (answer x).support)
    (r : AtPC (Batch.fromArgs x) s.mem (reserve (Batch.fromArgs x)) (s.pc+1281) 0 xs z) :
    Returned x b s xs z := by
  have low := r.2.low
  rw [Batch.start_eq x valid] at low
  obtain ⟨len,small,bits,words,zeros⟩ := list_bounds h hx
  have eq := (ForestArgs.rowWords_length xs).trans (congrArg (xs.length * ·) (Batch.rank x valid))
  refine ⟨r,low,r.2.upper.trans h.last_le,(Nat.size_le_size r.2.upper).trans h.last_bits,
    r.2.control.read,r.2.control.stored,len,small,bits,eq,?_,words,zeros⟩
  rw [eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _

/-- A joint return certificate at the original cost and at the uniform
bound. The latter can be used with any continuation and residual fuel. -/
structure Execution (x : Args) (b : ℕ) (P : Program) (s : State) (q : PMF (Rows x))
    (μ : PMF (Exit (Rows x))) : Prop where
  price : cost x P.length s.pc ≤ factor x * Unit b
  actual : Stage P s (cost x P.length s.pc) q (Returned x b s) μ
  uniform : Stage P s (factor x * Unit b) q (Returned x b s) μ
  law : μ.map (fun y => AppendRoots.readback (Batch.fromArgs x).n y.state.mem) = q
  paid : ∀ y ∈ μ.support, RouteKeysRAM.Paid P s y.state y.ticks

theorem execute (h : Sizes x P.length s.pc b) (valid : x.Valid) (high : 265 ≤ x.f)
    (input : ForestArgs.Input x s.mem) (tail : Guest.Clean x.frontier s.mem)
    (zero : s.mem 150 = 0) (live : s.halted = false) (site : Guest.Placed P s.pc (VacantForest.code s.pc)) :
    ∃ μ, Execution x b P s (answer x) μ := by
  obtain ⟨μ,path⟩ := launch valid high input tail zero live site
  have exactRun : Stage P s (cost x P.length s.pc) (answer x) (Returned x b s) μ := by
    refine ⟨path.segment,path.law,?_⟩
    intro y hy
    obtain ⟨r,time⟩ := path.post y hy
    refine ⟨returned h.toBounds valid ?_ r,time⟩
    rw [← path.law]
    exact (PMF.mem_support_map_iff ..).mpr ⟨y,hy,rfl⟩
  refine ⟨μ,cost_le h,exactRun,SearchFork.weaken exactRun (cost_le h),?_,?_⟩
  · rw [← exactRun.law, PMF.map, PMF.map]
    exact Flow.bind_on fun y hy => congrArg PMF.pure (exactRun.post y hy).1.read
  · exact fun y hy => RouteKeysRAM.paid_of_support (path.segment.physical y hy)
      (path.post y hy).1.2.live

/-- Original-rank interpretation for the actual empty-table experiment,
including recursive calls with a different current rank. -/
theorem forest {m : ℕ} (h : Sizes x P.length s.pc b) (valid : x.Valid)
    (A : Spec.Basis m (15*x.d+x.tail)) (t : Fin m → ℚ) (q : ℚ)
    (idx : x.i = (Projector.step A q x.n).index)
    (high : 265 ≤ x.f) (input : ForestArgs.Input x s.mem) (tail : Guest.Clean x.frontier s.mem)
    (zero : s.mem 150 = 0) (live : s.halted = false) (site : Guest.Placed P s.pc (VacantForest.code s.pc)) :
    ∃ μ, Execution x b P s (Forest.forest A t q RecPlan.fair x.n x.a x.reps []) μ := by
  have eq := SplitPaths.after_table A t q x.n x.a x.reps []
  dsimp only at eq
  have tree := VacantForest.tree valid A t q idx
  dsimp only at tree
  rw [eq, ← tree]
  exact execute h valid high input tail zero live site

#print axioms VacantForest.code
#print axioms ForestArgs.text
#print axioms setup_run
#print axioms launch
#print axioms returned
#print axioms execute
#print axioms forest
end CVPRelease.VacantRate
