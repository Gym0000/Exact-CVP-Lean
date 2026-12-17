import ExactCVP.ReleaseSpineProgress

/-!
# Completeness of the computed list

A trace ends at an actual full cut. There is no constructor for exhaustion
of fuel. The induction reserves one call beyond the *outgoing* rank, so it
still applies when the first frame leaves the rank unchanged.
-/

namespace CVPRelease.Spine

variable {m n a fuel : ℕ} {xs : Fin m → ℚ} {v : ℚ} {f g : Frame m}
    {fs : List (Frame m)}

/-- A complete execution from any suffix. The recursive case links the
returned variance and the offset to the next frame of the very same list. -/
inductive Trace (xs : Fin m → ℚ) (n : ℕ) : List (Frame m) → Prop
  | last {f : Frame m} (ctx : Context xs n f) (stop : f.result.variance = none) :
      Trace xs n [f]
  | more {f g : Frame m} {fs : List (Frame m)} (ctx : Context xs n f)
      (edge : Follows f g)
      (rest : Trace xs n (g :: fs)) : Trace xs n (f :: g :: fs)

/-- Even after a zero cut, the new outgoing rank is strictly less than
the old one. Thus the recursion cannot reach zero fuel on an open edge. -/
theorem run_trace (hm : m ≤ n) (hx : ∀ j, 0 ≤ xs j) (ha : a ≤ m) (hv : 0 < v)
    (hf : (call xs a v n).remaining < fuel) : Trace xs n (run xs n fuel a v) := by
  induction fuel generalizing a v with
  | zero => exact (Nat.not_lt_zero _ hf).elim
  | succ k ih =>
    let f := call xs a v n
    have hc : Context xs n f := ⟨ha, (Nat.sub_le m a).trans hm, hv, rfl⟩
    rw [run]
    cases hu : f.result.variance with
    | none =>
      exact .last hc hu
    | some u =>
      obtain ⟨hp, he⟩ := hc.next hx hu
      have hsmall := he.rank_drop.trans_le (Nat.le_of_lt_succ hf)
      have ht := ih (f.finish_le ha) hp hsmall
      have hhead : (run xs n k f.finish u).head? = some (call xs f.finish u n) := by
        cases k with
        | zero => exact (Nat.not_lt_zero _ hsmall).elim
        | succ k => exact head_run ..
      obtain ⟨fs, hfs⟩ := List.head?_eq_some_iff.mp hhead
      rw [hfs] at ht
      change Trace xs n (f :: run xs n k f.finish u)
      rw [hfs]
      exact .more hc he ht

/-- No lattice hypotheses or lower bound on the budget are necessary.
In particular, this includes the empty input at budget zero. -/
theorem plan_trace (hm : m ≤ n) (hx : ∀ j, 0 ≤ xs j) (hv : 0 < v) :
    Trace xs n (plan xs v n) :=
  run_trace hm hx (Nat.zero_le _) hv (Nat.lt_succ_of_le (Nat.sub_le m _))

namespace Trace

theorem context (h : Trace xs n fs) : ∀ f ∈ fs, Context xs n f := by
  induction h with
  | last hc _ => simpa using hc
  | more hc _ _ ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hc
    · exact ih f hf

theorem chain (h : Trace xs n fs) : fs.IsChain Follows := by
  induction h with
  | last => exact .singleton _
  | more _ he _ ih => exact .cons_cons he ih

/-- Every pair in time order has strictly decreasing projected ranks.
The incoming rank of the first frame is deliberately excluded. -/
theorem descent (h : Trace xs n fs) :
    fs.Pairwise (fun f g : Frame m => g.remaining < f.remaining) := by
  let R := fun f g : Frame m => g.remaining < f.remaining
  let _ : Trans R R R := ⟨fun h₁ h₂ => Nat.lt_trans h₂ h₁⟩
  exact (h.chain.imp (S := R) (fun _ _ he => he.rank_drop)).pairwise

theorem increasing (h : Trace xs n fs) :
    fs.Pairwise (fun f g : Frame m => f.finish < g.finish) := by
  let R := fun f g : Frame m => f.finish < g.finish
  let _ : Trans R R R := ⟨fun h₁ h₂ => Nat.lt_trans h₁ h₂⟩
  exact (h.chain.imp (S := R) (fun _ _ he => he.finish_lt)).pairwise

/-- Strict decrease relative to the incoming rank at every position
except possibly position zero. -/
theorem tail_progress (h : Trace xs n fs) :
    ∀ g ∈ fs.tail, 0 < g.cut ∧ g.remaining < g.cols := by
  induction h with
  | last => simp
  | more _ he _ ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨he.removes, he.cols.symm ▸ he.rank_drop⟩
    · exact ih g hg

/-- A terminal frame is present, and has projected rank zero. -/
theorem terminal (h : Trace xs n fs) :
    ∃ f, fs.getLast? = some f ∧ f.finish = m ∧ f.remaining = 0 ∧
      f.result.variance = none := by
  induction h with
  | @last f hc hs =>
    have ht := hc.terminal.mp hs
    exact ⟨f, rfl, ht, by rw [Frame.remaining, ht, Nat.sub_self], hs⟩
  | more _ _ _ ih => rwa [List.getLast?_cons_cons]

/-- Every nonterminal result has an actual next frame in the list. -/
theorem successor (h : Trace xs n fs) (hf : f ∈ fs) (ht : f.finish < m) :
    ∃ before g after, fs = before ++ f :: g :: after ∧ Follows f g := by
  induction h with
  | last hc hs =>
    obtain rfl := List.mem_singleton.mp hf
    exact (ht.ne (hc.terminal.mp hs)).elim
  | @more a b bs _ he _ ih =>
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨[], b, bs, rfl, he⟩
    obtain ⟨pre, g, post, heq, hedge⟩ := ih hf
    exact ⟨a :: pre, g, post, congrArg (a :: ·) heq, hedge⟩

/-- The list is reproduced exactly by every sufficient fuel allowance.
This also provides a restart theorem for the tail of a complete execution. -/
theorem replay (h : Trace xs n fs) :
    ∀ {f : Frame m}, fs.head? = some f → ∀ k, fs.length ≤ k →
      run xs n k f.start f.variance = fs := by
  induction h with
  | @last a hc hs =>
    intro f hf k hk
    obtain rfl : a = f := Option.some.inj hf
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [run, ← hc.eq_call, hs]
  | @more a b bs hc he _ ih =>
    intro f hf k hk
    obtain rfl : a = f := Option.some.inj hf
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [run, ← hc.eq_call, he.variance]
      rw [← he.start]
      exact congrArg (a :: ·) (ih rfl k (Nat.le_of_succ_le_succ hk))

end Trace

/-- Additional fuel leaves every recorded field unchanged. -/
theorem plan_stable (hm : m ≤ n) (hx : ∀ j, 0 ≤ xs j) (hv : 0 < v)
    (hf : m + 1 ≤ fuel) : run xs n fuel 0 v = plan xs v n :=
  (plan_trace hm hx hv).replay (head_plan ..) fuel ((length_plan ..).2.trans hf)

end CVPRelease.Spine
