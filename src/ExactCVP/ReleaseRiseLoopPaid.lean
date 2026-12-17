import ExactCVP.ReleaseRiseLoopVisit

/-! # Composition with the exact fuel as a postcondition index

The same exit carries the table, the physical state and the number of ticks.
The index lets us retain the individual reader visits and slot returns when
composing calls of different lengths on different random outcomes.
-/
namespace CVPRelease.RiseLoop

open LinftySVP.Algorithm (Program State run)
open CVPRelease.Flow (Exit Segment)
open FlagImage (Stage)

/-- A stage with an additional invariant indexed by the actual stopping time. -/
structure Paid {α : Type} (P : Program) (s : State) (b : ℕ) (p : PMF α)
    (inv : α → State → ℕ → Prop) (μ : PMF (Exit α)) : Prop where
  segment : Segment P s b μ
  law : μ.map Exit.value = p
  post : ∀ e ∈ μ.support, inv e.value e.state e.ticks ∧ e.state.time ≤ s.time+b

namespace Paid
variable {α β : Type} {P : Program} {s t : State} {k b c : ℕ} {p : PMF α}
  {inv : α → State → ℕ → Prop} {next : β → State → ℕ → Prop}
  {μ : PMF (Exit α)} {out : α → State → Prop}

theorem stage (h : Paid P s b p inv μ)
    (imp : ∀ a z k, inv a z k → out a z) : Stage P s b p out μ :=
  ⟨h.segment,h.law,fun e he => ⟨imp _ _ _ (h.post e he).1,(h.post e he).2⟩⟩

theorem ofStage (h : Stage P s b p out μ)
    (imp : ∀ e ∈ μ.support, out e.value e.state → inv e.value e.state e.ticks) :
    Paid P s b p inv μ :=
  ⟨h.segment,h.law,fun e he => ⟨imp e he (h.post e he).1,(h.post e he).2⟩⟩

theorem weaken (h : Paid P s b p inv μ) (le : b ≤ c) : Paid P s c p inv μ :=
  ⟨h.segment.weaken le,h.law,fun e he =>
    ⟨(h.post e he).1,(h.post e he).2.trans (Nat.add_le_add_left le _)⟩⟩

theorem point (path : run P k s = PMF.pure t) (live : t.halted = false)
    (time : t.time ≤ s.time + b) (a : α) (post : inv a t k) :
    ∃ ν, Paid P s b (PMF.pure a) inv ν := by
  have hk : k ≤ b := Nat.le_of_add_le_add_left ((PublicCopy.live_ticks
    (H := P) (k := k) (s := s) (by rw [path,PMF.mem_support_pure_iff]) live).trans time)
  have seg := (Flow.at_entry P t a).prepend path
  refine ⟨_,seg.weaken (by simpa),?_,?_⟩
  · rw [PMF.pure_map,PMF.pure_map]; rfl
  · intro e he
    obtain rfl := (PMF.mem_support_pure_iff ..).mp (show e ∈
      (PMF.pure (Exit.after k ⟨a,t,0⟩)).support by rwa [PMF.pure_map] at he)
    exact ⟨post,time⟩

theorem before (path : run P k s = PMF.pure t) (live : t.halted = false)
    (time : t.time ≤ s.time + b)
    (h : Paid P t c p (fun a z i => inv a z (k+i)) μ) :
    ∃ ν, Paid P s (b+c) p inv ν := by
  have hk : k ≤ b := Nat.le_of_add_le_add_left ((PublicCopy.live_ticks
    (H := P) (k := k) (s := s) (by rw [path,PMF.mem_support_pure_iff]) live).trans time)
  refine ⟨_,(h.segment.prepend path).weaken (Nat.add_le_add_right hk _),?_,?_⟩
  · rw [PMF.map_comp]; exact h.law
  · intro e he
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp he
    exact ⟨(h.post y hy).1,((h.post y hy).2.trans
      (Nat.add_le_add_right time _)).trans_eq (Nat.add_assoc ..)⟩

/-- Selection is made only on the support of the actual stopped experiment. -/
theorem follow (h : Paid P s b p inv μ) (q : α → PMF β)
    (act : ∀ e ∈ μ.support, inv e.value e.state e.ticks →
      ∃ ν, Paid P e.state c (q e.value) (fun a z i => next a z (e.ticks+i)) ν) :
    ∃ ν, Paid P s (b+c) (p.bind q) next ν := by
  obtain ⟨f,ok⟩ := Adaptive.select_on μ
    (fun e ν => Paid P e.state c (q e.value) (fun a z i => next a z (e.ticks+i)) ν)
    (fun e he => act e he (h.post e he).1)
  refine ⟨_,h.segment.seq (ν:=f) (fun e he => (ok e he).segment),?_,?_⟩
  · rw [Flow.marginal,← h.law,PMF.bind_map]
    exact Flow.bind_on fun e he => (ok e he).law
  · intro e he
    obtain ⟨y,hy,he⟩ := (PMF.mem_support_bind_iff ..).mp he
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp he
    exact ⟨((ok y hy).post z hz).1,(((ok y hy).post z hz).2.trans
      (Nat.add_le_add_right (h.post y hy).2 _)).trans_eq (Nat.add_assoc ..)⟩

theorem after (h : Paid P s b p inv μ) {post : α → State → ℕ → Prop}
    (act : ∀ e ∈ μ.support, inv e.value e.state e.ticks →
      ∃ z k, run P k e.state = PMF.pure z ∧ z.halted = false ∧
        z.time ≤ e.state.time+c ∧ post e.value z (e.ticks+k)) :
    ∃ ν, Paid P s (b+c) p post ν := by
  have ext : ∃ ν, Paid P s (b+c) (p.bind PMF.pure) post ν := by
    refine h.follow PMF.pure ?_
    intro e he i
    obtain ⟨z,k,path,live,time,done⟩ := act e he i
    exact point path live time _ done
  rwa [PMF.bind_pure] at ext

end Paid

#print axioms Paid.point
#print axioms Paid.follow
#print axioms Paid.after
end CVPRelease.RiseLoop
