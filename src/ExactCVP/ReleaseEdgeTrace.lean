import ExactCVP.ReleaseEdgeCode

/-!
# Composition with exact instruction counts

Keep the witness used by `Compose.Runs` at its exact length. In particular the
prefix theorem is about actual writes in the caller program, including control
transfers. Both loops use the same countdown rule.
-/

namespace CVPRelease.Edge

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

structure ExactRun (W : Window) (t : Text) (m u : Memory) (k : ℕ) (E : Finset ℕ) : Prop where
  steps : Steps W t m u k
  frame : SameOutside E m u
  writes : PrefixIn t m k E

namespace ExactRun

variable {W : Window} {t b : Text} {m u v : Memory} {k l : ℕ} {E F : Finset ℕ}

theorem runs (path : ExactRun W t m u k E) {post : Memory → Prop} (result : post u) :
    Runs W t m k E post :=
  ⟨u, k, path.steps, le_rfl, result, path.frame, path.writes⟩

theorem ofBlock (ops : Ops) (safe : safeBlock W ops m) (written : writesIn E ops m) :
    ExactRun W (block ops) m (evalBlock ops m) ops.length E :=
  ⟨Steps.block ops safe, evalBlock_frame written, prefixIn_block ops safe written⟩

theorem enlarge (path : ExactRun W t m u k E) (sub : E ⊆ F) : ExactRun W t m u k F :=
  ⟨path.steps, path.frame.mono sub, prefixIn_mono path.writes sub⟩

theorem seq (first : ExactRun W t m u k E) (next : ExactRun W b u v l E) :
    ExactRun W (.seq t b) m v (k+l) E := by
  refine ⟨first.steps.seq next.steps, first.frame.trans next.frame, ?_⟩
  simpa only [Finset.union_self] using prefixIn_seq first.steps first.writes next.writes

/-- An invariant may depend on the value of the countdown. It need only be
stable under the compiler's control write, with no entry value required there. -/
theorem countdown {r : Fin 256} {n ticks : ℕ} {I : ℕ → Memory → Prop}
    (room : ctl < W.hi) (ctrl : ctl ∈ E) (bound : n ≤ W.hi)
    (counter : ∀ j s, I j s → s r.val = (j : ℤ))
    (stable : ∀ j s, I j s → I j (s.update ctl 1))
    (step : ∀ j s, j < n → I (j+1) s → ∃ z, ExactRun W b s z ticks E ∧ I j z)
    (start : I n m) :
    ∃ z, ExactRun W (.whilePos r b) m z (n * (ticks + 3) + 3) E ∧ I 0 z ∧ z ctl = 1 := by
  suffices loop : ∀ a ≤ n, ∀ s, I a s →
      ∃ z, ExactRun W (.whilePos r b) s z (a * (ticks + 3) + 3) E ∧ I 0 z ∧ z ctl = 1 from
    loop n le_rfl m start
  intro a
  induction a with
  | zero =>
    intro _ s inv
    have zero : s r.val = 0 := by simpa using counter _ _ inv
    have off : ¬0 < s r.val := by omega
    have wide : bits (s r.val) ≤ (W.env 0).width := by rw [zero]; exact Nat.zero_le _
    rw [Nat.zero_mul, Nat.zero_add]
    exact ⟨_, ⟨Steps.whileDone off room wide, (SameOutside.refl E s).update ctrl 1,
      prefixIn_whileDone off ctrl⟩, stable 0 s inv, by simp⟩
  | succ a ih =>
    intro ha s inv
    have eq := counter _ _ inv
    have on : 0 < s r.val := by omega
    have wide : bits (s r.val) ≤ (W.env 0).width := eq ▸ address_word (ha.trans bound)
    obtain ⟨y, one, next⟩ := step a s ha inv
    obtain ⟨z, tail, done, last⟩ := ih (Nat.le_of_succ_le ha) _ (stable _ y next)
    rw [show (a+1) * (ticks+3)+3 = 1+ticks+2+(a*(ticks+3)+3) by rw [Nat.succ_mul]; omega]
    exact ⟨z, ⟨Steps.whileMore on room wide one.steps tail.steps,
      (one.frame.update ctrl 1).trans tail.frame,
      prefixIn_whileMore on ctrl one.steps one.writes tail.writes⟩, done, last⟩

/-- Specialize to any embedding. The span includes the deterministic PMF,
instruction bounds at every prefix and the charged-time estimate. -/
theorem placed (path : ExactRun W t m u k E) {post : Memory → Prop} (result : post u)
    (P : Program) (s : State) (hm : s.mem = m) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered t) s.pc))
    (L : ℕ) (limit : s.pc + (lowered t).size ≤ L) :
    ∃ z : State, z.pc = s.pc + (lowered t).size ∧ z.halted = false ∧ post z.mem ∧
      Span W L P s z k ∧ z.time ≤ s.time + W.unit L * k ∧
      WritePrefix P s k E ∧ ∀ j ≤ k, ∀ v ∈ (run P j s).support, SameOutside E m v.mem := by
  obtain ⟨z, mem, pc, running, spans⟩ := path.steps s hm
  have span := spans P live code L limit
  have pre := path.writes P s hm live code
  refine ⟨z, pc, running live, mem.symm ▸ result, span, span.time, pre, ?_⟩
  intro j hj v hv
  exact hm ▸ pre.frame j hj v hv

end ExactRun

#print axioms ExactRun.countdown
#print axioms ExactRun.placed

end CVPRelease.Edge
