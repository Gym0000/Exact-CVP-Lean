import ExactCVP.ReleaseCorrBatchFrame

/-! # Locating a particular occurrence on the charged path -/

namespace CVPRelease.CorrBatch

open LinftySVP.Algorithm (Program State run)
open LinftySVP.Algorithm.Structured (At fragment_length testState)
open LinftySVP.Layered (test_run)
open Spec (Coeff)

variable {m n p q a k : ℕ} {d : Params m n} {P : Program} {s z : State}
    {x : Coeff n} {past rest : List (Coeff n)}

private theorem before_jump {r target : ℕ} (law : run P 1 s = PMF.pure (testState r target s))
    (h : Protected P (testState r target s) k q) : Protected P s (1+k) q := by
  rintro (_ | j) le y hy i lo hi
  · have same : y = s := (PMF.mem_support_pure_iff _ _).mp hy
    rw [same]
  · rw [Nat.add_comm j 1, Input.continue_run law] at hy
    exact h j (by omega) y hy i lo hi

/-- Split the chronological trace by input position, so equal roots at
different positions give distinct visits. -/
theorem History.locate (h : History d P p q a (past ++ x::rest) s z k)
    (place : At P (d.entry+5) (loop (d.entry+5))) (live : s.halted = false) :
    ∃ i u j v f, k = i+j+f ∧ run P i s = PMF.pure u ∧
      Visit d P (p+past.length*n) (q+(d.survivors past).length*n)
        (a+(d.survivors past).length) rest.length x u v j ∧
      Protected P v f (q+(d.survivors past).length*n+d.taken x*n) := by
  obtain ⟨test, _, _, back⟩ := loop_parts place
  induction past generalizing p q a k s with
  | nil =>
    cases h with
    | @cons _ _ _ i j _ _ _ y _ guard visit safe _ =>
      have go := test_run live (show P[s.pc]? = some (.jmpPos 104 d.site) by rw [guard, test])
      have jump := test_run visit.live (show P[y.pc]? = some (.jmpPos 103 (d.entry+5)) by
        rw [visit.pc, back])
      simp only [Params.survivors, CVP.NearTable.survivors, List.filterMap_nil,
        List.length_nil, Nat.zero_mul, Nat.add_zero]
      exact ⟨1, _, i, y, 1+j, by omega, go, visit, before_jump jump safe⟩
  | cons r past ih =>
    cases h with
    | @cons _ _ _ i j _ _ _ y _ guard visit _ tail =>
      have go := test_run live (show P[s.pc]? = some (.jmpPos 104 d.site) by rw [guard, test])
      have jump := test_run visit.live (show P[y.pc]? = some (.jmpPos 103 (d.entry+5)) by
        rw [visit.pc, back])
      have first := (Input.continue_run go i).trans visit.law
      have pre := (Input.continue_run first 1).trans jump
      obtain ⟨b, u, c, v, f, len, law, later, fixed⟩ := ih tail rfl
      refine ⟨1+i+1+b, u, c, v, f, by omega, (Input.continue_run pre b).trans law, ?_⟩
      rw [d.survivors_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_mul,
        show p+(past.length*n+n) = p+n+past.length*n by omega, ← Nat.add_assoc q, ← Nat.add_assoc a]
      exact ⟨later, fixed⟩

/-- Recover a visit from the original entry, including its load, caller
and emission clocks in `Visit.parts`. At **every** later clock the actual
prefix is precisely the successful occurrences through this visit. -/
theorem Execution.visit_at
    (r : Execution d P p q (past ++ x::rest) s z k) :
    let prev := d.survivors past
    let filled := prev ++ d.out x
    ∃ i u j v f, k = i+j+f ∧ run P i s = PMF.pure u ∧
      Visit d P (p+past.length*n) (q+prev.length*n) prev.length rest.length x u v j ∧
      run P f v = PMF.pure z ∧
      ∀ b ≤ f, ∀ y ∈ (run P b v).support, Rows y.mem q filled := by
  intro prev filled
  obtain ⟨g, w, h, rfl, init, loopRun⟩ := r.parts
  have atLoop := r.code.right
  rw [fragment_length, init_size, r.entry] at atLoop
  obtain ⟨i, u, j, v, f, len, law, visit, fixed⟩ := loopRun.visits.locate atLoop init.live
  rw [Nat.zero_add] at visit
  have enter := (init.resume i).trans law
  have finish : run P f v = PMF.pure z := by
    have toVisit := (Input.continue_run enter j).trans visit.law
    rw [← Input.continue_run toVisit, show g+i+j+f = g+h by omega, r.law]
  refine ⟨g+i, u, j, v, f, by omega, enter, visit, finish, ?_⟩
  have output : Rows z.mem q (filled ++ d.survivors rest) := by
    have eq : d.survivors (past ++ x::rest) = filled ++ d.survivors rest := by
      rw [show d.survivors (past ++ x::rest) = prev ++ d.survivors (x::rest) from
        List.filterMap_append, d.survivors_cons]
      exact (List.append_assoc _ _ _).symm
    rw [← eq]
    exact r.output
  have front : Rows z.mem q filled := by
    intro i x hi
    have lt := (List.getElem?_eq_some_iff.mp hi).choose
    exact output i x (by rw [List.getElem?_append_left lt, hi])
  have size : q+filled.length*n = q+(d.survivors past).length*n+d.taken x*n := by
    unfold filled prev
    rw [List.length_append, Nat.add_mul, ← Nat.add_assoc]
  have high := r.buffers.output
  intro b le y hy
  apply front.keep
  intro addr lo hi
  rw [size] at hi
  exact (fixed b le y hy addr (by omega) hi).trans
    (fixed f le_rfl z (by rw [finish]; simp) addr (by omega) hi).symm

end CVPRelease.CorrBatch
#print axioms CVPRelease.CorrBatch.History.locate
#print axioms CVPRelease.CorrBatch.Execution.visit_at
