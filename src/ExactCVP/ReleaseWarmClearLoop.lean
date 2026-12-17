import ExactCVP.ReleaseWarmClearMove

/-! # Exact countdown paths, including the empty transfer -/

namespace CVPRelease.WarmClear

open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun RowAt TableAt)
open Spec (Basis fractions rows)
open ActualTags (queries bitLift)

variable {W : Window} {s u : Memory} {a b p q l k : ℕ} {d : ℤ} {x : Fin l → ℤ}

theorem MoveSpace.high (h : MoveSpace W p q l a b d) : 257 < p := h.low.trans_le h.before

theorem MoveArgs.keep (args : MoveArgs p q l a b d s) (hp : 257 < p)
    (fr : SameOutside (moving p l) s u) : MoveArgs p q l a b d u := by
  refine ⟨(fr 213 ?_).trans args.next, (fr 31 ?_).trans args.src, (fr 32 ?_).trans args.rows,
    (fr 33 ?_).trans args.cols, (fr 34 ?_).trans args.bias, (fr 39 ?_).trans args.len⟩
  all_goals rw [moving, Finset.mem_union, mem_local, mem_rg]; omega

theorem Source.keep (src : Source W q a b d x s) (space : MoveSpace W p q l a b d)
    (fr : SameOutside (moving p l) s u) : Source W q a b d x u := by
  have keep (i : Fin l) : u (q + offset a b i.val) = s (q + offset a b i.val) := by
    have := space.low
    have := space.read i
    apply fr
    rw [moving, Finset.mem_union, mem_local, mem_rg]
    omega
  exact ⟨fun i => by rw [keep]; exact src.value i, fun i => by rw [keep]; exact src.small i,
    src.result⟩

structure Progress (W : Window) (p q a b : ℕ) (d : ℤ) (x : Fin l → ℤ) (k : ℕ)
    (s : Memory) : Prop where
  args : MoveArgs p q l a b d s
  src : Source W q a b d x s
  one : s 35 = 1
  count : s 30 = (k : ℤ)
  done : ∀ i : Fin l, k ≤ i.val → s (p+i.val) = x i

theorem ctrl_moving : ctl ∈ moving p l :=
  Finset.mem_union_left _ (show ctl ∈ localRegs by decide)

theorem Progress.control (h : Progress W p q a b d x k s) (space : MoveSpace W p q l a b d) :
    Progress W p q a b d x k (s.update ctl 1) := by
  have fr := (SameOutside.refl (moving p l) s).update ctrl_moving 1
  have := space.high
  refine ⟨h.args.keep space.high fr, h.src.keep space fr, ?_, ?_, fun i hi => ?_⟩
  · simp [show ctl = 256 from rfl, Finsupp.update_apply, h.one]
  · simp [show ctl = 256 from rfl, Finsupp.update_apply, h.count]
  · exact (OutStream.transfer_keep s (show p+i.val ≠ 256 by omega)).trans (h.done i hi)

theorem Progress.round (h : Progress W p q a b d x (k+1) s)
    (space : MoveSpace W p q l a b d) (hk : k < l) :
    ∃ u, ExactRun W moveBody s u 10 (moving p l) ∧ Progress W p q a b d x k u := by
  let i : Fin l := ⟨k,hk⟩
  have hp := space.high
  have hq := space.low
  have endp := space.top
  have lt := space.read i
  obtain ⟨v, path, count, one, fromPtr, toPtr⟩ := index_exact space h.args i h.one h.count
  have idx := path.enlarge (show localRegs ⊆ moving p l from Finset.subset_union_left)
  have data := h.src.keep space idx.frame
  have args := h.args.keep hp idx.frame
  obtain ⟨u, write, value⟩ := transfer_exact (by omega) (by omega) (by omega)
    fromPtr toPtr args.bias space.bias (data.small i) (data.value i) (data.result i)
  have sub : ({38, p+i.val} : Finset ℕ) ⊆ moving p l := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [moving, Finset.mem_union, mem_local, mem_rg]
    omega
  have step := idx.seq (write.enlarge sub)
  refine ⟨u, step, h.args.keep hp step.frame, h.src.keep space step.frame,
    (write.frame 35 ?_).trans one, (write.frame 30 ?_).trans count, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  intro j hj
  rcases hj.eq_or_lt with e | lt'
  · have eq : i = j := Fin.ext e
    exact eq ▸ value
  · have ne : j.val ≠ i.val := Nat.ne_of_gt lt'
    rw [write.frame _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      path.frame _ (by rw [mem_local]; omega)]
    exact h.done j lt'

/-- Read the original words and advance the allocator by exactly their number. -/
theorem move_exact (space : MoveSpace W p q l a b d) (args : MoveArgs p q l a b d s)
    (src : Source W q a b d x s) :
    ∃ u, ExactRun W move s u (moveTicks l) (moved p l) ∧
      u 213 = ((p+l : ℕ) : ℤ) ∧ RowAt u p x := by
  have hp := space.high
  have endp := space.top
  have room : 256 < W.hi := by omega
  have len : l ≤ W.hi := by omega
  obtain ⟨v, start, one, cnt⟩ := start_exact room len args.len
  have head := start.enlarge (show localRegs ⊆ moving p l from Finset.subset_union_left)
  have init : Progress W p q a b d x l v :=
    ⟨args.keep hp head.frame, src.keep space head.frame, one, cnt,
      fun i hi => False.elim (i.isLt.not_ge hi)⟩
  obtain ⟨y, loop, final, _⟩ := ExactRun.countdown (r := r[30]) (b := moveBody)
    (ticks := 10) (I := Progress W p q a b d x) room ctrl_moving len
    (fun _ _ h => h.count) (fun _ _ h => h.control space)
    (fun _ _ hk h => h.round space hk) init
  obtain ⟨u, bump, next⟩ := advance_exact hp endp final.args.next final.args.len
  have sub : moving p l ⊆ moved p l := Finset.subset_insert ..
  have small : ({213} : Finset ℕ) ⊆ moved p l := Finset.singleton_subset_iff.mpr
    (Finset.mem_insert_self ..)
  refine ⟨u, (head.enlarge sub).seq ((loop.enlarge sub).seq (bump.enlarge small)),
    next, fun i => ?_⟩
  exact (bump.frame _ (by rw [Finset.mem_singleton]; omega)).trans (final.done i (Nat.zero_le _))

#print axioms move_exact

end CVPRelease.WarmClear
