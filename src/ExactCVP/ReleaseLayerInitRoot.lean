import ExactCVP.ReleaseLayerInitRootCost

/-! # Handoff to the real clipped root scan and emitter -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image, run → execute

namespace CVPRelease.LayerInit

abbrev RootResult (a : Source) (B : ℕ) := LayerJoin.RootResult a.table (a.top B) a.N B

noncomputable def count (a : Source) (B : ℕ) := (LayerJoin.topHits a.table B).length
noncomputable def rootBudget (a : Source) (B : ℕ) :=
  ticks a.u + LayerJoin.rootTicks a.table (count a B)
noncomputable def rootWrites (a : Source) (B : ℕ) :=
  writes a ∪ LayerJoin.rootWrites a.table (a.top B) B

def RootDone (a : Source) (B : ℕ) (m v : Mem) :=
  ∃ w, RootReady a B m w ∧ RootResult a B w v ∧
    v 115 = ((a.topWindow B).hi : ℤ) ∧ v 212 = m 204 - v 204

variable {a : Source} {m y v : Mem} {P : Image} {s w z : CPU} {B k : ℕ}

theorem root_done (ready : RootReady a B m y) (result : RootResult a B y v) :
    RootDone a B m v :=
  ⟨y,ready,result,(result.kept 115 (.inl (by decide))).trans ready.endPtr,
    by rw [result.debit,ready.saved]⟩

theorem withRoot_run (h : Valid a) (input : Input a m) (quota : m 204 = (B : ℤ))
    (level : a.j = 0) :
    Runs (a.topWindow B) withRoot m (rootBudget a B) (rootWrites a B) (RootDone a B m) := by
  refine (root_run h input quota).seq ?_
  intro y _ ready
  exact (root_consumer ready.space ready.entry ready.quota level).result
    (fun _ _ result => root_done ready result)

/-- A budget and write frame determined before learning the count. -/
theorem withRoot_capacity (h : Valid a) (input : Input a m) (quota : m 204 = (B : ℤ))
    (level : a.j = 0) :
    Runs (a.topWindow B) withRoot m (ticks a.u+LayerJoin.rootTicks a.table B)
      (writes a ∪ LayerJoin.rootArena a.table (a.top B) B) (RootDone a B m) := by
  refine (root_run h input quota).seq ?_
  intro y _ ready
  exact (LayerJoin.root_capacity ready.space ready.entry ready.quota level).result
    (fun _ _ result => root_done ready result)

theorem withMiddle_capacity (h : Valid a) (high : MiddleHigh a) (input : Input a m) :
    Runs a.midWindow withMiddle m (middleBudget a)
      (writes a ∪ LayerJoin.middleArena a.table a.mid) (MiddleDone a m) :=
  (withMiddle_run h high input).mono
    (Finset.union_subset_union (Finset.Subset.refl _) (LayerJoin.middle_subset ..))
    le_rfl (fun _ _ res => res)

abbrev RootLinked (P : Image) (s : CPU) (a : Source) (B : ℕ) :=
  Linked P s a B (4*a.u) root LayerJoin.root (LayerJoin.rootTicks a.table (count a B))
    (LayerJoin.rootWrites a.table (a.top B) B) (RootReady a B s.mem) (RootResult a B)

theorem withRoot_placed (h : Valid a) (input : Input a s.mem) (quota : s.mem 204 = (B : ℤ))
    (level : a.j = 0) (live : s.halted = false) (installed : At P s.pc (code withRoot s.pc)) :
    ∃ w z k, RootLinked P s a B w z k := by
  obtain ⟨w,init⟩ := root_placed h input quota live installed.first
  have ready := init.returned.value
  obtain ⟨z,k,run⟩ := link (post := RootResult a B) h input init ready.space.free
    (root_consumer ready.space ready.entry ready.quota level) live installed
  exact ⟨w,z,k,run⟩

theorem root_bound (a : Source) (B : ℕ) :
    rootBudget a B ≤ (a.u+count a B+1)*(26+LayerJoin.stepRate a.n a.j a.table.pathBits) :=
  combined_steps (by omega) (LayerJoin.root_bound a.table (count a B) le_rfl)

theorem root_time (l : RootLinked P s a B w z k) :
    z.time ≤ s.time + (a.u+count a B+1)*joinedRate a.n a.j a.table.coeffBits
      a.table.pathBits a.u.size (2*a.N).size (address a B s.pc) :=
  l.time le_rfl (by change (lowered withRoot).size < 512; rw [withRoot_size]; decide)
    (by omega) (LayerJoin.root_bound a.table (count a B) le_rfl)

/-- For a root that returns at most one row per input on average, the
whole joined computation is linear in the input count times the rate.
The standalone setup needs no such condition. -/
theorem root_linear (l : RootLinked P s a B w z k) (small : count a B ≤ a.u) :
    z.time ≤ s.time + (a.u+1)*(2*joinedRate a.n a.j a.table.coeffBits
      a.table.pathBits a.u.size (2*a.N).size (address a B s.pc)) := by
  rw [← Nat.mul_assoc]
  exact (root_time l).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)

end CVPRelease.LayerInit
