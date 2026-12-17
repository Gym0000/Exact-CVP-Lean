import ExactCVP.ReleaseFlagContracts

/-! # A deterministic prefix, a variable stochastic call and its deterministic continuation -/
noncomputable section
namespace CVPRelease.FlagImage
open LinftySVP.Algorithm (Program State run run_add WellFormed)
open CVPRelease.Flow
variable {α β : Type} {P : Program} {s t u : State} {b c : ℕ} {μ : PMF (Exit α)}

theorem Local.join (h : Local P s t b) (g : Local P t u c) : Local P s u (b+c) := by
  obtain ⟨m,h₁,a⟩ := h.run
  obtain ⟨n,h₂,d⟩ := g.run
  exact ⟨⟨m+n,Nat.add_le_add h₁ h₂,by rw [run_add,a,PMF.pure_bind,d]⟩,
    (g.time.trans (Nat.add_le_add_right h.time _)).trans_eq (Nat.add_assoc ..),g.live⟩

theorem Local.exit (h : Local P s t b) (a : α) :
    ∃ ν : PMF (Exit α), Segment P s b ν ∧ ν.map Exit.value = PMF.pure a ∧
      ∀ z ∈ ν.support, z.value = a ∧ z.state = t := by
  obtain ⟨k,hk,path⟩ := h.run
  have seg := (at_entry P t a).prepend path
  refine ⟨_,seg.weaken (by simpa),?_,?_⟩
  · rw [PMF.pure_map,PMF.pure_map]; rfl
  · intro z hz
    rw [PMF.pure_map,PMF.mem_support_pure_iff] at hz
    subst z
    exact ⟨rfl,rfl⟩

/-- The invariant is indexed by the actual decoded value (or the accumulated
history). Intermediate array contents need never be duplicated on the RAM. -/
structure Stage (P : Program) (s : State) (b : ℕ) (p : PMF α)
    (endAt : α → State → Prop) (μ : PMF (Exit α)) : Prop where
  segment : Segment P s b μ
  law : μ.map Exit.value = p
  post : ∀ z ∈ μ.support, endAt z.value z.state ∧ z.state.time ≤ s.time+b

variable {p : PMF α} {pre : α → State → Prop} {after : β → State → Prop}

theorem Stage.point (h : Local P s t b) (a : α) (post : pre a t) :
    ∃ ν, Stage P s b (PMF.pure a) pre ν := by
  obtain ⟨ν,seg,law,exactEnd⟩ := h.exit a
  refine ⟨ν,seg,law,fun z hz => ?_⟩
  obtain ⟨v,st⟩ := exactEnd z hz
  rw [v,st]
  exact ⟨post,h.time⟩

theorem Stage.before (h : Stage P t c p pre μ) (first : Local P s t b) :
    ∃ ν, Stage P s (b+c) p pre ν := by
  obtain ⟨k,hk,run⟩ := first.run
  refine ⟨_,(h.segment.prepend run).weaken (Nat.add_le_add_right hk _),?_,?_⟩
  · rw [PMF.map_comp]; exact h.law
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    obtain ⟨post,time⟩ := h.post z hz
    exact ⟨post,(time.trans (Nat.add_le_add_right first.time _)).trans_eq (Nat.add_assoc ..)⟩

theorem Stage.follow (h : Stage P s b p pre μ) (q : α → PMF β)
    (act : ∀ z ∈ μ.support, pre z.value z.state → ∃ ν, Stage P z.state c (q z.value) after ν) :
    ∃ ν, Stage P s (b+c) (p.bind q) after ν := by
  obtain ⟨f,ok⟩ := Adaptive.select_on μ
    (fun z ν => Stage P z.state c (q z.value) after ν)
    (fun z hz => act z hz (h.post z hz).1)
  refine ⟨_,h.segment.seq (ν:=f) (fun z hz => (ok z hz).segment),?_,?_⟩
  · rw [Flow.marginal,← h.law,PMF.bind_map]
    exact Flow.bind_on fun z hz => (ok z hz).law
  · intro y hy
    obtain ⟨z,hz,hy⟩ := (PMF.mem_support_bind_iff ..).mp hy
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    obtain ⟨post,time⟩ := (ok z hz).post x hx
    exact ⟨post,(time.trans (Nat.add_le_add_right (h.post z hz).2 _)).trans_eq (Nat.add_assoc ..)⟩

theorem Stage.next (h : Stage P s b p pre μ) (f : α → β)
    (act : ∀ z ∈ μ.support, pre z.value z.state → ∃ u, Local P z.state u c ∧ after (f z.value) u) :
    ∃ ν, Stage P s (b+c) (p.map f) after ν := by
  refine h.follow (fun a => PMF.pure (f a)) ?_
  intro z hz hp
  obtain ⟨u,run,res⟩ := act z hz hp
  exact Stage.point run _ res

#print axioms Stage.follow
#print axioms Stage.next
end CVPRelease.FlagImage
