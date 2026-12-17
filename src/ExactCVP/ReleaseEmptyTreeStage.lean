import ExactCVP.ReleaseEmptyTreeCost

/-! # One placed segment at each of the three return sites -/

namespace CVPRelease.EmptyTree
open LinftySVP.Algorithm (Memory Program State run run_add bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP CVP.BinaryFiber CVP.IntegerAveraging
open FlagImage (Stage Local)
open CVPRelease.Flow (Exit Segment)
open Guest (Clean)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {a : Args} {xs : List (Vec a.n)} {P : Program} {s : State}
  {v : a.Matrix → State} {out final copied ret : a.Label → State} {delay : a.Label → ℕ}

noncomputable def exits (a : Args) (z : a.Label → State) (k : a.Label → ℕ) :=
  a.law.map fun x => Exit.mk x (z x) (a.fixed+k x)

theorem mem_exits (z : a.Label → State) (k : a.Label → ℕ) (x : a.Label) :
    Exit.mk x (z x) (a.fixed+k x) ∈ (exits a z k).support :=
  (PMF.mem_support_map_iff ..).mpr ⟨x,a.support x,rfl⟩

/-- The suffix length is allowed to depend on the sampled pair. No
padding is run before returning control to the caller. -/
theorem of_suffix {b : ℕ} {z : a.Label → State} {k : a.Label → ℕ}
    {post : a.Label → State → Prop} (fixed : run P a.fixed s = a.law.map out)
    (tail : ∀ x, run P (k x) (out x) = PMF.pure (z x))
    (ok : ∀ x, post x (z x)) (ticks : ∀ x, a.fixed+k x ≤ b)
    (cost : ∀ x, (z x).time ≤ s.time+b) :
    Stage P s b a.law post (exits a z k) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact ticks x
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    change z x ∈ (run P (a.fixed+k x) s).support
    rw [run_add,fixed,PMF.bind_map]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨x,hx,by rw [Function.comp_apply,tail]; simp⟩
  · intro N hN
    obtain ⟨w,_⟩ := a.law.support_nonempty
    have le : a.fixed ≤ N := (Nat.le_add_right ..).trans ((ticks w).trans hN)
    conv_lhs => rw [← Nat.add_sub_of_le le,run_add,fixed,PMF.bind_map]
    rw [exits,PMF.bind_map]
    apply congrArg a.law.bind
    funext x
    change run P (N-a.fixed) (out x) = run P (N-(a.fixed+k x)) (z x)
    have := ticks x
    rw [show N-a.fixed = k x+(N-(a.fixed+k x)) by omega,run_add,tail,PMF.pure_bind]
  · rw [exits,PMF.map_comp]
    exact PMF.map_id _
  · intro y hy
    obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact ⟨ok x,cost x⟩

theorem Execution.stage (r : Execution P s a v out final delay) :
    Stage P s (a.treeCharge P.length s.pc) a.law (Peeled a s) (exits a final delay) := by
  have b := a.tree_bound P.length s.pc
  refine of_suffix r.run_eq (fun x => (r.peel x).returned.span.run) r.peeled ?_ ?_
  · intro x
    have := r.ticks x
    omega
  · intro x
    have := r.time x
    omega

noncomputable def copyDelay (a : Args) (delay : a.Label → ℕ) (x : a.Label) :=
  delay x+a.copyTicks x
noncomputable def duration (a : Args) (delay : a.Label → ℕ) (x : a.Label) :=
  copyDelay a delay x+4

theorem Appended.tail (r : Appended P s a xs v out final copied delay) (x : a.Label) :
    run P (copyDelay a delay x) (out x) = PMF.pure (copied x) := by
  rw [copyDelay,run_add,(r.peel x).returned.span.run,PMF.pure_bind,r.copy_run]

theorem Appended.stage (r : Appended P s a xs v out final copied delay) :
    Stage P s (a.appendCharge P.length s.pc) a.law (Collected a xs s)
      (exits a copied (copyDelay a delay)) := by
  have b := a.tree_bound P.length s.pc
  refine of_suffix r.run_eq r.tail r.result ?_ ?_
  · intro x
    have := r.ticks x
    have := a.tree_append P.length s.pc x
    unfold copyDelay
    omega
  · intro x
    have := r.time x
    have := r.charge x
    have := a.tree_append P.length s.pc x
    omega

namespace Physical
variable (r : Physical P s a xs v out final copied ret delay)
include r

theorem tail_run (x : a.Label) :
    run P (duration a delay x) (out x) = PMF.pure (ret x) := by
  rw [duration,run_add,r.tail,PMF.pure_bind,(r.reset x).run_eq]

theorem ticks_le (x : a.Label) :
    a.fixed+duration a delay x ≤ a.charge P.length s.pc := by
  have := a.tree_total P.length s.pc x
  have := r.ticks x
  unfold duration copyDelay
  omega

theorem time_le (x : a.Label) : (ret x).time ≤ s.time+a.charge P.length s.pc := by
  have := a.tree_total P.length s.pc x
  have := r.time x
  have := r.charge x
  have last : (ret x).time ≤ (copied x).time+a.restartTime := (r.reset x).paid
  omega

theorem stage : Stage P s (a.charge P.length s.pc) a.law (Returned a xs s)
    (exits a ret (duration a delay)) :=
  of_suffix r.run_eq r.tail_run r.returned r.ticks_le r.time_le

theorem resume (fuel : ℕ) (large : a.charge P.length s.pc ≤ fuel) :
    run P fuel s = (Poisson.uniform a.Matrix).bind fun M =>
      (Poisson.uniform a.Tape).bind fun t =>
        run P (fuel-(a.fixed+duration a delay (M,t))) (ret (M,t)) := by
  rw [r.stage.segment.resume fuel large,exits,PMF.bind_map,Args.law,PMF.bind_bind]
  apply congrArg (Poisson.uniform a.Matrix).bind
  funext M
  rw [PMF.bind_map]
  rfl

/-- A continuation is required to run from the actual physical exit,
including the joint law of the cursor and counters. -/
theorem consumer {β : Type} {b : ℕ} {post : β → State → Prop} (q : a.Label → PMF β)
    (use : ∀ x, Returned a xs s x (ret x) → ∃ μ, Stage P (ret x) b (q x) post μ) :
    ∃ μ, Stage P s (a.charge P.length s.pc+b) (a.law.bind q) post μ := by
  apply r.stage.follow
  intro y hy
  obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  exact use x

end Physical

#print axioms of_suffix
#print axioms Execution.stage
#print axioms Appended.stage
#print axioms Physical.stage
#print axioms Physical.resume
#print axioms Physical.consumer
end CVPRelease.EmptyTree
