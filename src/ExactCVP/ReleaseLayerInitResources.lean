import ExactCVP.ReleaseLayerInitArena

/-!
# Time and sparse storage at every clock

The caller may have arbitrary unrelated large words. We measure growth
above the larger of its incoming live space and recorded peak. This also
covers an incoming state whose peak field is stale.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image, run → execute,
  step → machineStep, space → liveSpace, run_add → execute_add

namespace CVPRelease.LayerInit

def storage (s : CPU) := max s.peak (liveSpace s.mem)

variable {P : Image} {s z v w : CPU} {k j T : ℕ}

private theorem step_storage (h : v ∈ (machineStep P s).support) :
    s.time ≤ v.time ∧ storage v ≤ storage s + 2*(v.time-s.time) := by
  unfold machineStep FasterSVP.RAM.step at h
  split at h
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp h
    simp
  · split at h
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp h
      simp [storage]
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp h
      change s.time ≤ s.time + 1 ∧ max (max s.peak (liveSpace s.mem)) (liveSpace s.mem) ≤
        max s.peak (liveSpace s.mem) + 2*(s.time+1-s.time)
      omega
    · rename_i d _
      obtain ⟨b,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      have growth := LinftySVP.Algorithm.space_update_le s.mem d (if b then (1 : ℤ) else 0)
      have bit : LinftySVP.Algorithm.bits (if b then (1 : ℤ) else 0) ≤ 1 := by cases b <;> decide
      dsimp only [storage,FasterSVP.RAM.State.advance,FasterSVP.RAM.Instr.cost,
        LinftySVP.Algorithm.addressBits,LinftySVP.Algorithm.bits,liveSpace] at *
      omega
    · rename_i instr _ _ _
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp h
      have growth := exec_space_growth instr s.mem s.pc
      dsimp only [storage,FasterSVP.RAM.State.advance,LinftySVP.Algorithm.instructionCost,liveSpace] at *
      omega

theorem run_storage (h : v ∈ (execute P k s).support) :
    s.time ≤ v.time ∧ storage v ≤ storage s + 2*(v.time-s.time) := by
  induction k generalizing s with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp h
    simp
  | succ k ih =>
    obtain ⟨y,one,tail⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    have first := step_storage one
    have rest := ih tail
    omega

/-- The allowance is relative to the original caller. In particular a
negative sentinel of arbitrary size is not charged again at each step. -/
def Resources (P : Image) (s : CPU) (k T : ℕ) : Prop :=
  ∀ j ≤ k, ∀ v ∈ (execute P j s).support,
    s.time ≤ v.time ∧ v.time ≤ s.time+T ∧
      v.peak ≤ storage s+2*T ∧ liveSpace v.mem ≤ storage s+2*T

theorem resources (run : execute P k s = PMF.pure z) (time : z.time ≤ s.time+T) :
    Resources P s k T := by
  intro j hj v hv
  obtain ⟨u,hu⟩ := (execute P (k-j) v).support_nonempty
  have done : u ∈ (execute P k s).support := by
    rw [← Nat.add_sub_of_le hj,execute_add]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨v,hv,hu⟩
  rw [run] at done
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp done
  obtain ⟨lo,growth⟩ := run_storage hv
  have hi := (run_storage hu).1.trans time
  have cost := growth.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (show v.time-s.time ≤ T by
    omega)) _)
  exact ⟨lo,hi,(le_max_left ..).trans cost,(le_max_right ..).trans cost⟩

variable {a : Source} {c t B : ℕ} {b : Text} {post : Mem → Prop}

theorem Placed.resources (r : Placed P s a c t b post z) :
    Resources P s (ticks a.u) ((a.u+1)*timeRate a.N.size (address a c s.pc)) :=
  LayerInit.resources r.returned.span.run r.time

theorem middle_resources (l : MiddleLinked P s a w z k) :
    Resources P s (ticks a.u+k) ((a.u+1)*joinedRate a.n a.j a.table.coeffBits
      a.table.pathBits a.u.size (2*a.N).size (address a a.u s.pc)) :=
  resources l.returned.span.run (middle_time l)

theorem root_resources (l : RootLinked P s a B w z k) :
    Resources P s (ticks a.u+k) ((a.u+count a B+1)*joinedRate a.n a.j a.table.coeffBits
      a.table.pathBits a.u.size (2*a.N).size (address a B s.pc)) :=
  resources l.returned.span.run (root_time l)

end CVPRelease.LayerInit
