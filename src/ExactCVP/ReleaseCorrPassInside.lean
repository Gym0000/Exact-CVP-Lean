import ExactCVP.ReleaseCorrPassObserve

/-! # No instruction is fetched from a surrounding host before return -/

namespace CVPRelease.CorrPass

open LinftySVP.Algorithm (Memory Program State Instr run step)
open LinftySVP.Algorithm.Structured (At fragment fragment_length testState testState_pc)
open LinftySVP.Layered (test_run)
open LinftySVP.Layered.Main (Window ctl Text lowered)
open LinftySVP.Layered.Main.Impl.Kit (Steps)
open CorrFrame (Within)
open CorrBatch (Params)
open Spec (Basis Coeff)

variable {m n a q e k l i j : ℕ} {d : Params m n} {P : Program} {s v y z : State}

private theorem live_before (law : run P k s = PMF.pure z) (live : z.halted = false)
    (le : j ≤ k) (hy : y ∈ (run P j s).support) : y.halted = false := by
  obtain ⟨w, hw, rest⟩ := LinftySVP.Algorithm.run_support_extend P s y le hy
  rw [law, PMF.mem_support_pure_iff] at hw
  subst w
  cases stop : y.halted with
  | false => rfl
  | true =>
    rw [LinftySVP.Algorithm.run_halted P _ _ stop, PMF.mem_support_pure_iff] at rest
    rw [rest, stop] at live
    contradiction

theorem fetch_live (law : run P k s = PMF.pure z) (live : z.halted = false)
    (lt : j < k) (hy : y ∈ (run P j s).support) :
    ∃ op : Instr, P[y.pc]? = some op ∧ op ≠ .halt := by
  have on := live_before law live lt.le hy
  have next (w : State) (hw : step P y = PMF.pure w) : w.halted = false := by
    apply live_before law live (show j+1 ≤ k from lt)
    rw [LinftySVP.Algorithm.run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨y, hy, by
      rw [LinftySVP.Algorithm.run_one, hw]; simp⟩
  cases get : P[y.pc]? with
  | none =>
    have : true = false := next { y with halted := true }
      (by simp [step, FasterSVP.RAM.step, on, get])
    contradiction
  | some op =>
    refine ⟨op, rfl, ?_⟩
    rintro rfl
    have : true = false := next _ (LinftySVP.Algorithm.step_halt P y on get)
    contradiction

/-- For a host-independent text path, pad the very same text with halts
to its left and leave its right open. Any excursion would halt this run. -/
theorem text_within {W : Window} {t : Text} {u : Memory}
    (path : Steps W t s.mem u k) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered t) s.pc)) :
    Within P s k s.pc (lowered t).size := by
  let part := fragment ctl (lowered t) s.pc
  let Q : Program := List.replicate s.pc .halt ++ part
  have pad : At Q s.pc part := Correction.at_pad _ _
  obtain ⟨w, _, _, on, hosts⟩ := path s rfl
  have law := (hosts Q live pad _ le_rfl).run
  have inside (j : ℕ) (lt : j < k) (v : State) (hv : v ∈ (run Q j s).support) :
      s.pc ≤ v.pc ∧ v.pc < s.pc+(lowered t).size ∧ v.halted = false ∧
        P[v.pc]? = Q[v.pc]? := by
    obtain ⟨op, get, nh⟩ := fetch_live law (on live) lt hv
    have hi := (List.getElem?_eq_some_iff.mp get).choose
    simp only [Q, List.length_append, List.length_replicate] at hi
    have lo : s.pc ≤ v.pc := by
      by_contra! small
      simp only [Q, List.getElem?_append_left (by simpa using small : v.pc <
        (List.replicate s.pc (.halt : Instr)).length), List.getElem?_replicate,
        ite_eq_left small, Option.some.injEq] at get
      exact nh get.symm
    have p : v.pc-s.pc < part.length := by omega
    have same := (code _ p).trans (pad _ p).symm
    rw [Nat.add_sub_of_le lo] at same
    rw [show part.length = (lowered t).size from fragment_length ..] at hi
    exact ⟨lo, hi, live_before law (on live) lt.le hv, same⟩
  intro j lt v hv
  have lift : v ∈ (run Q j s).support := by
    induction j generalizing v with
    | zero => exact hv
    | succ j ih =>
      rw [LinftySVP.Algorithm.run_add] at hv ⊢
      obtain ⟨u, hu, tail⟩ := (PMF.mem_support_bind_iff ..).mp hv
      have h := ih (by omega) u hu
      have same := (inside j (by omega) u h).2.2.2
      have eq : step P u = step Q u := by unfold step FasterSVP.RAM.step; rw [same]
      exact (PMF.mem_support_bind_iff ..).mpr ⟨u, h, by
        rw [LinftySVP.Algorithm.run_one, ← eq, ← LinftySVP.Algorithm.run_one]; exact tail⟩
  obtain ⟨lo, hi, active, _⟩ := inside j lt v lift
  exact ⟨lo, hi, active⟩

private theorem join {f : ℕ} (lhs : Within P s k e l) (law : run P k s = PMF.pure v)
    (rhs : Within P v j (e+l) f) : Within P s (k+j) e (l+f) := by
  intro b hb u hu
  by_cases small : b < k
  · obtain ⟨lo, hi, live⟩ := lhs b small u hu
    exact ⟨lo, by omega, live⟩
  · rw [show b = k+(b-k) by omega, Input.continue_run law] at hu
    obtain ⟨lo, hi, live⟩ := rhs _ (by omega) u hu
    exact ⟨by omega, by omega, live⟩

theorem visit_within {x : Coeff n} (live : s.halted = false)
    (visit : CorrBatch.Visit d P a q i j x s z k) : Within P s k d.site 165 := by
  obtain ⟨_, u, _, w, _, rfl, load, call, emit⟩ := visit.parts
  have first := text_within load.path live load.code
  have middle := (CorrFrame.Framed.mk call.toExecution call.locations).inside call.code
  have last := text_within emit.path call.live emit.code
  rw [visit.entry, CorrBatch.load_size] at first
  rw [call.entry] at middle
  rw [call.pc, call.entry, CorrBatch.emit_size] at last
  exact join (join first load.law middle) ((load.resume _).trans call.law) last

private theorem history_within {xs : List (Coeff n)}
    (code : At P (d.entry+5) (CorrBatch.loop (d.entry+5)))
    (live : s.halted = false) (h : CorrBatch.History d P a q i xs s z k) :
    Within P s k (d.entry+5) 168 := by
  obtain ⟨test, _, _, back⟩ := CorrBatch.loop_parts code
  induction h with
  | @nil _ _ _ s z cur guard stop =>
    have zero : s.mem 104 = 0 := by simpa using cur.left
    have jump := test_run live (show P[s.pc]? = some (.jmpPos 104 d.site) by rw [guard, test])
    intro b hb u hu
    rcases show b = 0 ∨ b = 1 by omega with rfl | rfl
    · obtain rfl : u = s := (PMF.mem_support_pure_iff _ _).mp hu
      exact ⟨guard.ge, by omega, live⟩
    · rw [jump, PMF.mem_support_pure_iff] at hu
      subst u
      exact ⟨by simp [testState_pc, zero, guard], by simp [testState_pc, zero, guard], rfl⟩
  | @cons _ _ _ i j x xs s v z guard visit _ _ ih =>
    have jump := test_run live (show P[s.pc]? = some (.jmpPos 104 d.site) by rw [guard, test])
    have toBack := (Input.continue_run jump i).trans visit.law
    have ret := test_run visit.live
      (show P[v.pc]? = some (.jmpPos 103 (d.entry+5)) by rw [visit.pc, back])
    have tail := ih rfl
    intro b hb u hu
    by_cases zero : b = 0
    · subst b
      obtain rfl : u = s := (PMF.mem_support_pure_iff _ _).mp hu
      exact ⟨guard.ge, by omega, live⟩
    by_cases mid : b < 1+i
    · rw [show b = 1+(b-1) by omega, Input.continue_run jump] at hu
      obtain ⟨lo, hi, on⟩ := visit_within rfl visit _ (by omega) u hu
      unfold CorrBatch.Params.site at lo hi
      exact ⟨by omega, by omega, on⟩
    by_cases edge : b = 1+i
    · rw [edge, toBack, PMF.mem_support_pure_iff] at hu
      subst u
      rw [visit.pc]
      unfold CorrBatch.Params.site
      exact ⟨by omega, by omega, visit.live⟩
    rw [show b = 1+i+1+(b-(1+i+1)) by omega, Input.continue_run
      ((Input.continue_run toBack 1).trans ret)] at hu
    exact tail _ (by omega) u hu

theorem Execution.inside {p : CorrInit.Config} {B : Basis m n} {t : Fin m → ℚ}
    {us R : List (Coeff n)} (r : Execution p B t us R a q P s y v z k) :
    Within P s (prepTicks n+k) s.pc 234 := by
  have first := text_within r.front.path.steps r.liveIn
    (show At P s.pc _ by rw [← prepare_eq]; exact r.code.left)
  rw [prep_size] at first
  obtain ⟨_, w, _, rfl, init, loop⟩ := r.batch.parts
  have start := text_within init.path r.front.live init.code
  rw [r.front.pc, CorrBatch.init_size] at start
  have code := r.batch.code.right
  rw [fragment_length, CorrBatch.init_size, r.batch.entry] at code
  have rest := history_within code init.live loop.visits
  exact join first r.front.law (join start init.law rest)

#print axioms text_within
#print axioms Execution.inside

end CVPRelease.CorrPass
