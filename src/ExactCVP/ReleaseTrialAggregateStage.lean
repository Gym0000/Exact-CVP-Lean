import ExactCVP.ReleaseTrialAggregateHistory

/-!
# Executing a fold with prices depending on its current address

The remaining allocation allowance at a common word width gives an
induction invariant. Each continuation is selected only at supported
returns. The resulting joint law retains the actual ticks and state.
-/

namespace CVPRelease.TrialAggregate

open LinftySVP.Algorithm (Program State run run_add)
open TrialFold (fee)
open TurnTable (Request)
open CVPRelease.Flow (Exit)
open FlagImage (Stage Local)
open PaidFold (Plan)
open CVP.Parameters (Schedule Cost)

variable {α β σ : Type}

/-- Local contracts, indexed by the real remaining list and accumulator.
Only the incoming width is used to price a visit or the final close. -/
structure Turns (q : Policy) (n L : ℕ) (which : List Request → Port) (last : Port)
    (p : Plan Request α σ β) : Prop where
  visit : ∀ r rs s a, p.input (r::rs) a s →
    let F := cursor (which (r::rs)) s
    ∃ μ, Stage p.host s (charge q n L (fee (q.price.fees n L) r) F) (p.draw r)
      (fun x t => p.input rs (p.update a x) t ∧
        cursor (which rs) t ≤ F + allocation q n L (fee (q.alloc.fees n L) r) F) μ
  close : ∀ s a, p.input [] a s →
    let F := cursor (which []) s
    ∃ t, Local p.host s t (charge q n L (q.price.fees n L).done F) ∧
      p.output (p.finish a) t ∧
      cursor last t ≤ F + allocation q n L (q.alloc.fees n L).done F

/-- The reserved total at a fixed width strictly fits in that width. -/
def Safe (q : Policy) (n L B F : ℕ) (rs : List Request) : Prop :=
  F + total rs (q.alloc.fees n L) * factor (q.offset n L) q.d B < 2 ^ B

variable {P : Program} {q : Policy} {n L B F G k : ℕ} {s : State}
    {which : List Request → Port} {last : Port} {r : Request} {rs : List Request}
    {p : Plan Request α σ β} {c : Schedule} {I : Cost}

theorem Safe.entry (cap : Covered c n L rs) (start : F.size ≤ I n L) :
    Safe q n L (width c q I n L) F rs := by
  rw [width_eq]
  have key := CursorBound.key q.d (q.offset n L) F (envelope c q.alloc n L)
    (I n L) _ (Nat.size_le.mp start) (Nat.lt_size_self _)
  exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (cap q.alloc)) _) key

theorem Safe.bits (h : Safe q n L B F rs) : F.size ≤ B :=
  Nat.size_le.mpr (lt_of_le_of_lt (Nat.le_add_right ..) h)

theorem Safe.next (h : Safe q n L B F (r::rs))
    (inc : G ≤ F + allocation q n L (fee (q.alloc.fees n L) r) F) :
    Safe q n L B G rs := by
  rw [allocation_eq] at inc
  have step := inc.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (factor_mono (q.offset n L) q.d h.bits)) _)
  rw [Safe, total_cons, Nat.add_mul, ← Nat.add_assoc] at h
  exact lt_of_le_of_lt (Nat.add_le_add_right step _) h

theorem Safe.pay (h : Safe q n L B F rs) (v : ℕ) :
    charge q n L v F ≤ v * factor (q.offset n L) q.e B := by
  rw [charge_eq]
  exact Nat.mul_le_mul_left _ (factor_mono _ _ h.bits)

/-- The witness on each branch is attached to the exit after adding the
ticks of its first visit. -/
def Recorded (P : Program) (q : Policy) (n L : ℕ)
    (which : List Request → Port) (last : Port) (rs : List Request)
    (s : State) (k : ℕ) (law : PMF β) (out : β → State → Prop)
    (μ : PMF (Exit β)) : Prop :=
  Stage P s k law out μ ∧ ∀ y ∈ μ.support, History P q n L which last rs s y

theorem Turns.close_run (h : Turns q n L which last p)
    {a : σ} (input : p.input [] a s) (safe : Safe q n L B (cursor (which []) s) []) :
    ∃ μ, Recorded p.host q n L which last [] s
      (total [] (q.price.fees n L) * factor (q.offset n L) q.e B)
      (p.reference [] a) p.output μ := by
  obtain ⟨t,loc,out,room⟩ := h.close s a input
  obtain ⟨k,hk,path⟩ := loc.run
  let y : Exit β := ⟨p.finish a,t,k⟩
  have physical : t ∈ (run p.host k s).support := by
    rw [path]; exact (PMF.mem_support_pure_iff ..).mpr rfl
  have le := safe.pay (q.price.fees n L).done
  rw [p.start]
  refine ⟨PMF.pure y, ⟨⟨?_,?_,?_⟩,?_,?_⟩,?_⟩
  · intro z hz
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    exact hk.trans le
  · intro z hz
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    exact physical
  · intro N big
    rw [PMF.pure_bind]
    have kn : k ≤ N := (hk.trans le).trans big
    calc
      run p.host N s = run p.host (k + (N-k)) s := by rw [Nat.add_sub_of_le kn]
      _ = _ := by rw [run_add, path, PMF.pure_bind]
  · rw [PMF.pure_map]
  · intro z hz
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    exact ⟨out,loc.time.trans (Nat.add_le_add_left le _)⟩
  · intro z hz
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    exact History.close ⟨physical,room,hk,loc.time⟩

theorem Turns.record (h : Turns q n L which last p) {a : σ}
    (input : p.input rs a s) (safe : Safe q n L B (cursor (which rs) s) rs) :
    ∃ μ, Recorded p.host q n L which last rs s
      (total rs (q.price.fees n L) * factor (q.offset n L) q.e B)
      (p.reference rs a) p.output μ := by
  induction rs generalizing a s with
  | nil => exact h.close_run input safe
  | cons r rs ih =>
    obtain ⟨μ,visit⟩ := h.visit r rs s a input
    let A := fee (q.price.fees n L) r * factor (q.offset n L) q.e B
    let C := total rs (q.price.fees n L) * factor (q.offset n L) q.e B
    have first := widen visit (safe.pay _)
    have rest (x : Exit α) (hx : x ∈ μ.support) :
        ∃ ν, Recorded p.host q n L which last rs x.state C
          (p.reference rs (p.update a x.value)) p.output ν := by
      obtain ⟨next,room⟩ := (visit.post x hx).1
      exact ih next (safe.next room)
    obtain ⟨f,ok⟩ := Adaptive.select_on μ (fun x ν =>
      Recorded p.host q n L which last rs x.state C
        (p.reference rs (p.update a x.value)) p.output ν) rest
    rw [total_cons, Nat.add_mul, p.next]
    refine ⟨Flow.sequence μ f, ⟨first.segment.seq (ν := f) (fun x hx =>
      (ok x hx).1.segment), ?_, ?_⟩, ?_⟩
    · rw [Flow.marginal, ← visit.law, PMF.bind_map]
      exact Flow.bind_on fun x hx => (ok x hx).1.law
    · intro z hz
      obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
      obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      obtain ⟨out,time⟩ := (ok x hx).1.post y hy
      exact ⟨out,(time.trans (Nat.add_le_add_right (first.post x hx).2 C)).trans_eq
        (Nat.add_assoc s.time A C)⟩
    · intro z hz
      obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
      obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      exact History.cons (x := x)
        (Step.of_stage visit hx le_rfl (visit.post x hx).1.2) ((ok x hx).2 y hy)

/-- The entry width and the original counts suffice for every supported
return. The continuation runs on the same host with its residual fuel. -/
theorem Turns.execute (h : Turns q n L which last p) {a : σ}
    (input : p.input rs a s) (cap : Covered c n L rs)
    (start : (cursor (which rs) s).size ≤ I n L) :
    ∃ μ, Recorded p.host q n L which last rs s (price c q I n L)
      (p.reference rs a) p.output μ := by
  obtain ⟨μ,stage,paths⟩ := h.record input (Safe.entry cap start)
  exact ⟨μ,widen stage (Nat.mul_le_mul_right _ (cap q.price)),paths⟩

#print axioms Safe.entry
#print axioms Safe.bits
#print axioms Safe.pay
#print axioms Safe.next
#print axioms Turns.close_run
#print axioms Turns.record
#print axioms Turns.execute

end CVPRelease.TrialAggregate
