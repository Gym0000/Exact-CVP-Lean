import ExactCVP.ReleaseTurnTableStores

/-! # One counted pass over a flat list of requests -/

namespace CVPRelease.TurnTable

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open scoped RSA.Machine.Primitives
open Edge (ExactRun)

variable {W : Window} {s u : Memory} {X c Y h N f a n : ℕ}

variable {make : Text} {cost j : ℕ} {r : Request} {R : ℕ → Request}

def event (a : ℕ) := rg 23 4 ∪ insert 212 (rg a 3)

theorem mem_event {i : ℕ} :
    i ∈ event a ↔ (23 ≤ i ∧ i < 27) ∨ i = 212 ∨ a ≤ i ∧ i < a+3 := by
  simp only [event, Finset.mem_union, mem_rg, Finset.mem_insert]

theorem event_exact (lo : 258 ≤ a) (hi : a+3 ≤ W.hi) (one : s 20 = 1)
    (ptr : s 212 = (a:ℤ))
    (gen : ∃ v, ExactRun W make s v cost (rg 23 4) ∧ Ready W r v) :
    ∃ u, ExactRun W (.seq make emit) s u (cost+6) (event a) ∧
      u 212 = ((a+3:ℕ):ℤ) ∧ WordsAt u a (encode [r]) := by
  obtain ⟨v, path, ready⟩ := gen
  obtain ⟨u, last, endp, words⟩ := emit_exact lo hi ((path.frame 20 (by decide)).trans one)
    ((path.frame 212 (by decide)).trans ptr) ready
  exact ⟨u, (path.enlarge Finset.subset_union_left).seq
    (last.enlarge Finset.subset_union_right), endp, words⟩

def Generator (W : Window) (X c Y h N n : ℕ) (R : ℕ → Request) (make : Text) (cost : ℕ) :=
  ∀ k < n, ∀ v : Memory, Inputs X c Y h N v → v 22 = (k:ℤ) →
    ∃ u, ExactRun W make v u cost (rg 23 4) ∧ Ready W (R k) u

/-- At countdown j exactly the first n-j triples have been stored. -/
structure Filling (X c Y h N f n : ℕ) (R : ℕ → Request) (j : ℕ) (s : Memory) : Prop where
  args : Inputs X c Y h N s
  one : s 20 = 1
  left : s 21 = (j:ℤ)
  index : s 22 = ((n-j:ℕ):ℤ)
  ptr : s 212 = ((f+3*(n-j):ℕ):ℤ)
  data : WordsAt s f (encode ((List.range (n-j)).map R))

theorem Filling.stable (inv : Filling X c Y h N f n R j s) (hf : 258 ≤ f) :
    Filling X c Y h N f n R j (s.update ctl 1) := by
  have fr := (SameOutside.refl ({256} : Finset ℕ) s).update (a := ctl) (by decide) 1
  refine ⟨inv.args.keep fr ?_, (fr 20 (by decide)).trans inv.one,
    (fr 21 (by decide)).trans inv.left, (fr 22 (by decide)).trans inv.index,
    (fr 212 (by decide)).trans inv.ptr, prefix_keep inv.data fr ?_⟩
  · intro i _ b
    rw [Finset.mem_singleton]
    omega
  · intro i b _
    rw [Finset.mem_singleton]
    omega

theorem Filling.round (inv : Filling X c Y h N f n R (j+1) s) (hj : j < n)
    (hf : 258 ≤ f) (hi : f+3*n ≤ W.hi) (gen : Generator W X c Y h N n R make cost) :
    ∃ u, ExactRun W (.seq (.seq make emit) (block advanceOps)) s u (cost+6+2) (region f n) ∧
      Filling X c Y h N f n R j u := by
  let i := n-(j+1)
  have small : i < n := by unfold i; omega
  have step : n-j = i+1 := by unfold i; omega
  have room : 256 < W.hi := by omega
  have atSlot : s 212 = ((f+3*i:ℕ):ℤ) := inv.ptr
  obtain ⟨v, path, endp, word⟩ := event_exact (by omega) (by omega) inv.one atSlot
    (gen i small _ inv.args inv.index)
  have low (d : ℕ) (hd : d ≤ 22) : d ∉ event (f+3*i) := by rw [mem_event]; omega
  obtain ⟨u, tail, left, ix⟩ := advance_exact (n := j) (k := i) room (by omega) (by omega)
    ((path.frame 20 (low _ (by decide))).trans inv.one)
    ((path.frame 21 (low _ (by decide))).trans inv.left)
    ((path.frame 22 (low _ (by decide))).trans inv.index)
  have past : WordsAt v f (encode ((List.range i).map R)) := by
    apply prefix_keep inv.data path.frame
    intro d b t
    rw [encode_length, List.length_map, List.length_range] at t
    rw [mem_event]
    unfold i
    omega
  have all : WordsAt v f (encode ((List.range (n-j)).map R)) := by
    rw [step, List.range_succ, List.map_append, List.map_singleton, encode_append]
    apply join_words past
    rw [encode_length, List.length_map, List.length_range]
    exact word
  have sub : event (f+3*i) ⊆ region f n := by
    intro d hd
    rw [mem_event] at hd
    rw [mem_region]
    omega
  have sub' : ({21,22} : Finset ℕ) ⊆ region f n := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [mem_region]
    omega
  have whole := (path.enlarge sub).seq (tail.enlarge sub')
  refine ⟨u, whole, inv.args.keep whole.frame ?_,
    (tail.frame 20 (by decide)).trans ((path.frame 20 (low _ (by decide))).trans inv.one),
    left, by rw [step]; exact ix, ?_, prefix_keep all tail.frame ?_⟩
  · intro d lo up
    rw [mem_region]
    omega
  · rw [tail.frame 212 (by decide), endp, step, show f+3*i+3 = f+3*(i+1) by omega]
  · intro d lo _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

/-- The closing test is paid even for a zero-length pass. -/
theorem pass_exact (hf : 258 ≤ f) (hi : f+3*n ≤ W.hi)
    (gen : Generator W X c Y h N n R make cost) (args : Inputs X c Y h N s)
    (one : s 20 = 1) (left : s 21 = (n:ℤ)) (idx : s 22 = 0) (ptr : s 212 = (f:ℤ)) :
    ∃ u, ExactRun W (pass make) s u (passTicks n cost) (region f n) ∧
      Inputs X c Y h N u ∧ u 20 = 1 ∧ u 212 = ((f+3*n:ℕ):ℤ) ∧
      WordsAt u f (encode ((List.range n).map R)) := by
  have start : Filling X c Y h N f n R n s :=
    ⟨args, one, left, by simp [idx], by simp [ptr], by simp [encode]⟩
  have control : ctl ∈ region f n := mem_region.mpr (.inr (.inr (.inl rfl)))
  obtain ⟨u, path, inv, _⟩ := ExactRun.countdown (r := r[21])
    (b := .seq (.seq make emit) (block advanceOps)) (ticks := cost+6+2)
    (I := Filling X c Y h N f n R) (W := W) (by change 256 < W.hi; omega)
    control (by omega) (fun _ _ x => x.left) (fun _ _ x => x.stable hf)
    (fun _ _ hj x => x.round hj hf hi gen) start
  exact ⟨u, path, inv.args, inv.one, inv.ptr, inv.data⟩

#print axioms pass_exact

end CVPRelease.TurnTable
