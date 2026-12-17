import ExactCVP.ReleasePeelRAMRun

/-! # Prefix frames of the loop and its caller -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.PeelRAM
open LayerInit (Source Valid nextSource)


variable {a : Source} {B k j q : ℕ}

/-- Header words that are constant for the entire peel. -/
def fixed (q : ℕ) : Prop := q = 100 ∨ q = 101 ∨ q = 105 ∨ q = 114 ∨ (116 ≤ q ∧ q < 120)

theorem fixed_protected (hq : fixed q) : LayerInit.protectedAt a q := by
  unfold fixed at hq
  unfold LayerInit.protectedAt
  omega

theorem body_fixed (h : Valid a) (high : 257 < a.p) (hq : fixed q) : q ∉ bodyWrites a := by
  have kept := fixed_protected (a := a) hq
  have free := (LayerInit.middle_space h (LayerInit.middle_high high)).free
  simp only [bodyWrites,LayerInit.middleWrites,Finset.mem_union,not_or]
  refine ⟨⟨h.excludes kept,free _ (LayerInit.protected_sub kept)⟩,?_⟩
  rw [mem_advance]
  unfold fixed at hq
  omega

theorem finish_fixed (h : Valid a) (hq : fixed q) : q ∉ finishWrites a B := by
  have kept := fixed_protected (a := a) hq
  have free := (LayerInit.root_space h B).free
  simp only [finishWrites,LayerInit.rootWrites,Finset.mem_union,Finset.mem_singleton,not_or]
  refine ⟨?_,h.excludes kept,free _ (LayerInit.protected_sub kept)⟩
  unfold fixed at hq
  omega

theorem descend_valid (h : Valid a) (high : 257 < a.p) (k : ℕ) :
    Valid (descend a k) ∧ 257 < (descend a k).p := by
  induction k generalizing a with
  | zero => exact ⟨h,high⟩
  | succ k ih =>
    exact ih (LayerInit.next_valid h (LayerInit.middle_high high)).1 (by rw [next_ptr]; omega)

theorem loop_fixed (h : Valid a) (high : 257 < a.p) (hq : fixed q) : q ∉ loopWrites a j := by
  induction j generalizing a with
  | zero =>
    rw [loopWrites,Finset.mem_singleton,show ctl = 256 from rfl]
    unfold fixed at hq
    omega
  | succ j ih =>
    rw [loopWrites,Finset.mem_union,not_or]
    exact ⟨body_fixed h high hq,
      ih (LayerInit.next_valid h (LayerInit.middle_high high)).1 (by rw [next_ptr]; omega)⟩

theorem writes_fixed (h : Valid a) (high : 257 < a.p) (hq : fixed q) : q ∉ writes a B := by
  rw [writes,Finset.mem_union,not_or]
  exact ⟨loop_fixed h high hq,finish_fixed (descend_valid h high a.j).1 hq⟩

theorem body_high (hi : 256 < q) (hit : q ∈ bodyWrites a) :
    a.p ≤ q ∧ q < (nextSource a).p := by
  rcases Finset.mem_union.mp hit with call | move
  · exact (LayerInit.middle_arena hi).mp ((Finset.union_subset_union
      (Finset.Subset.refl (LayerInit.writes a)) (LayerJoin.middle_subset a.table a.mid)) call)
  · rw [mem_advance] at move
    omega

theorem finish_high (hi : 256 < q) (hit : q ∈ finishWrites a B) :
    a.p ≤ q ∧ q < (a.topWindow B).hi := by
  rcases Finset.mem_union.mp hit with copy | call
  · rw [Finset.mem_singleton] at copy
    omega
  · exact (LayerInit.root_arena hi).mp ((Finset.union_subset_union
      (Finset.Subset.refl (LayerInit.writes a)) (LayerJoin.root_subset a.table (a.top B) B)) call)

theorem descend_ptr (a : Source) (j : ℕ) : a.p ≤ (descend a j).p := by rw [drift]; omega

theorem loop_high (hi : 256 < q) (hit : q ∈ loopWrites a j) :
    a.p ≤ q ∧ q < (descend a j).p := by
  induction j generalizing a with
  | zero =>
    rw [loopWrites,Finset.mem_singleton,show ctl = 256 from rfl] at hit
    omega
  | succ j ih =>
    rw [descend]
    rcases Finset.mem_union.mp hit with early | late
    · have bounds := body_high hi early
      exact ⟨bounds.1,bounds.2.trans_le (descend_ptr ..)⟩
    · obtain ⟨lo,top⟩ := ih late
      exact ⟨le_trans (by rw [next_ptr]; omega) lo,top⟩

theorem writes_high (hi : 256 < q) (hit : q ∈ writes a B) :
    a.p ≤ q ∧ q < firstFree a B := by
  rcases Finset.mem_union.mp hit with early | late
  · have bounds := loop_high hi early
    have later : (bottom a).p ≤ firstFree a B := by rw [firstFree,Source.root_cells]; omega
    exact ⟨bounds.1,bounds.2.trans_le later⟩
  · have bounds := finish_high hi late
    exact ⟨(descend_ptr a a.j).trans bounds.1,bounds.2⟩

/-- A retained cell is outside all write prefixes, including loop control. -/
def Retained (a : Source) (B q : ℕ) : Prop :=
  fixed q ∨ (256 < q ∧ (q < a.p ∨ firstFree a B ≤ q))

theorem retained (h : Valid a) (high : 257 < a.p) (hq : Retained a B q) : q ∉ writes a B := by
  rcases hq with bank | ⟨hi,apart⟩
  · exact writes_fixed h high bank
  · intro hit
    have := writes_high hi hit
    omega

variable {W : Window} {P : Image} {s z v : CPU}

theorem SplitRun.frame (r : SplitRun W P a B s z k) (h : Valid a) (high : 257 < a.p)
    (hj : j ≤ k) (hv : v ∈ (execute P j s).support) (hq : Retained a B q) :
    v.mem q = s.mem q :=
  r.saved j hj v hv q (retained h high hq)

theorem SplitRun.reserved (r : SplitRun W P a B s z k) (h : Valid a) (high : 257 < a.p)
    (hj : j ≤ k) (hv : v ∈ (execute P j s).support) (lo : 116 ≤ q) (hi : q < 120) :
    v.mem q = s.mem q :=
  r.frame h high hj hv (.inl (.inr (.inr (.inr (.inr ⟨lo,hi⟩)))))

theorem SplitRun.high_frame (r : SplitRun W P a B s z k)
    (hj : j ≤ k) (hv : v ∈ (execute P j s).support) (hi : 256 < q)
    (outside : q < a.p ∨ firstFree a B ≤ q) : v.mem q = s.mem q := by
  apply r.saved j hj v hv
  intro hit
  have := writes_high hi hit
  omega

theorem SplitRun.resident (r : SplitRun W P a B s z k) (h : Valid a) (e : Entry a B s.mem)
    (hj : j ≤ k) (hv : v ∈ (execute P j s).support) : LayerJoin.Resident a.table v.mem := by
  exact resident_transfer e.input.resident (fun _ mem =>
    r.high_frame hj hv (h.source mem).1 (.inl (h.source mem).2))

#print axioms writes_high
#print axioms writes_fixed
#print axioms SplitRun.frame
#print axioms SplitRun.resident

end CVPRelease.PeelRAM
