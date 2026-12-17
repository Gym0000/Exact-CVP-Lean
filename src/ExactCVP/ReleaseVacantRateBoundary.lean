import ExactCVP.ReleaseVacantRateTrace

/-! # Boundary checks with the real cost and physical entry -/

namespace CVPRelease.VacantRate.Boundary
open ForestArgs (Args emitArgs listArgs rowWords)
open ForestArgs.Boundary (start ports untouched)
open ForestLoop (Batch cursor)
open VacantForest (reserve cost)
open LinftySVP.Algorithm (Memory Program)
open LinftySVP.Algorithm.Structured (At)

/-- The numerical theorem includes the origin, where the entry itself
would fail the positive original-rank check. -/
theorem origin (mode : Bool) :
    let x : Args := ⟨0,0,0,0,0,0,0,mode⟩
    x.j = 0 ∧ x.arrivals = 1 ∧ x.cap = 1 ∧ x.frontier = 0 ∧
    cost x 0 0 ≤ factor x * Unit 0 ∧ allocation x < Capacity 0 := by
  intro x
  have h : Sizes x 0 0 0 := ⟨⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩,le_rfl,le_rfl⟩
  exact ⟨rfl,rfl,rfl,x.frontier_eq_base.mpr rfl,cost_le h,h.toBounds.allocation_lt⟩

/-- A full-width cursor and host, with an old count at least 2^k
and arbitrarily many remaining visits. Test the charge at the
simultaneous upper endpoints of all three ranges. No enumeration is needed. -/
theorem huge (k : ℕ) :
    let x : Args := ⟨1,0,0,k,0,k,2^k,false⟩
    let t := Batch.fromArgs x
    let p := t.last (reserve t)
    2^k ≤ t.slots ∧ k ≤ t.count ∧ x.frontier = 2^k ∧
      (VacantForest.args t p t.slots t.count).charge (2^k) (2^k) ≤
        (x.arrivals+x.cap+1)*treeUnit (k+1) ∧
      VacantForest.bound t (2^k) (2^k) ≤ (x.arrivals+x.cap+1)*treeUnit (k+1) ∧
      cost x (2^k) (2^k) ≤ factor x*Unit (k+1) := by
  intro x t p
  have h : Sizes x (2^k) (2^k) (k+1) :=
    ⟨⟨Nat.succ_pos _,Nat.zero_le _,Nat.zero_le _,Nat.le_succ _,Nat.zero_le _,
      Nat.le_succ _, Nat.size_pow.le⟩, Nat.size_pow.le,Nat.size_pow.le⟩
  have startBits := h.start.trans (show k+1 ≤ scale (k+1) by unfold scale; omega)
  refine ⟨?_,?_,x.frontier_eq_base.mpr rfl,
    charge_le h.toBounds h.host startBits le_rfl le_rfl le_rfl,
    bound_le h.toBounds h.host startBits,cost_le h⟩
  · apply le_trans _ (Nat.le_mul_of_pos_left x.cap x.reps_pos)
    rw [x.cap_eq]
    exact Nat.pow_le_pow_right (by decide) ((Nat.le_add_right k (19*x.d)).trans (Nat.le_add_right ..))
  · change k ≤ 32*(1+(k+2))
    omega

/-- The two modes with equal ranks still have different repetition counts. -/
theorem equal_ranks :
    let x := listArgs 1 0 1 1 300
    let y := emitArgs 1 1 1 300
    x.reps = 224 ∧ y.reps = 320 ∧
    cost x 1281 0 ≤ factor x * Unit 11 ∧ cost y 1281 0 ≤ factor y * Unit 11 := by
  intro x y
  refine ⟨by decide,by decide,cost_le ?_,cost_le ?_⟩
  all_goals constructor <;> first | decide | constructor <;> decide

def host : Program := [.halt,.halt,.halt] ++ (VacantForest.code 3 ++ [.randBit 139,.halt])

theorem installed : Guest.Placed host 3 (VacantForest.code 3) := (At.self host).right.left

theorem host_length : host.length = 1286 := by
  rw [host,List.length_append,List.length_append,VacantForest.length]
  rfl

theorem run_at_three {x : Args} (dirty : Memory) (v : x.Valid) (hi : 265 ≤ x.f)
    (h : Bounds x 11) (clear : Guest.Clean x.frontier dirty) (zero : dirty 150 = 0) :
    ∃ μ, Execution x 11 host (start x dirty) (answer x) μ := by
  have sizes : Sizes x host.length 3 11 := ⟨h,by rw [host_length]; decide,by decide⟩
  refine execute sizes v hi (ports x dirty) ?_ ?_ rfl installed
  · intro j hj
    have := x.front_le
    exact (untouched x dirty j (by omega)).trans (clear _ hj)
  · exact (untouched x dirty 150 (by decide)).trans zero

/-- Actual 288-turn auxiliary call at zero current rank and zero index.
The occupied interval is empty regardless of the stored count. -/
theorem zero_axis (dirty : Memory) (clear : Guest.Clean 265 dirty) (zero : dirty 150 = 0) :
    let x := emitArgs 1 0 0 265
    x.reps = 288 ∧ x.j = 0 ∧ x.frontier = 265 ∧
    ∃ μ, Execution x 11 host (start x dirty) (answer x) μ ∧
      ∀ e ∈ μ.support, e.state.pc = 1284 ∧
        (rowWords e.value).length = 0 ∧ (e.state.mem 117).toNat = e.value.length ∧
        e.value.length ≤ 4608 ∧ cursor e.state ≤ 265 + Capacity 11 := by
  intro x
  have eq : x.frontier = 265 := x.frontier_eq_base.mpr rfl
  have h : Bounds x 11 := by constructor <;> decide
  obtain ⟨μ,r⟩ := run_at_three dirty (ForestArgs.emit_valid (by decide)) (by decide)
    h (by rw [eq]; exact clear) zero
  refine ⟨by decide,rfl,eq,μ,r,fun e he => ?_⟩
  have out := (r.actual.post e he).1
  refine ⟨out.atPC.1,out.words.trans (Nat.mul_zero _),?_,out.count.trans ?_,
    out.upper.trans (Nat.add_le_add_right (by decide : x.f ≤ 265) _)⟩
  · rw [out.stored,Int.toNat_natCast]
  · decide

/-- The first output slot can be dirty, including signed data.
No execution premise asks for a clean concatenation. -/
theorem dirty_slot :
    let x := listArgs 1 0 1 0 265
    let m : Memory := Finsupp.single 265 (-17)
    (start x m).mem 265 = -17 ∧
      ∃ μ, Execution x 11 host (start x m) (answer x) μ := by
  intro x m
  have old : (start x m).mem 265 = -17 := by
    rw [untouched _ _ _ (by decide)]
    exact Finsupp.single_eq_same
  refine ⟨old, run_at_three m (ForestArgs.list_valid (by decide) (by decide))
    (by decide) (by constructor <;> decide) ?_ ?_⟩
  · intro i hi
    have lo : 265 < x.frontier := by decide
    exact Finsupp.single_eq_of_ne (by omega)
  · exact Finsupp.single_eq_of_ne (by decide)

#print axioms host
#print axioms origin
#print axioms huge
#print axioms equal_ranks
#print axioms zero_axis
#print axioms dirty_slot
end CVPRelease.VacantRate.Boundary
