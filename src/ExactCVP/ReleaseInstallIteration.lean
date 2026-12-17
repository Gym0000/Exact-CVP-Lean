import ExactCVP.ReleaseInstallLog

/-!
# One placed loop iteration

The last instruction is a single backward positive test. It has no write
target. In particular, there is no compiler control write to cell 256.
-/

namespace CVPRelease.Install

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose CVPRelease.Guest


/-- Eleven straight instructions and the absolute back edge. -/
def iterationCode (target : ℕ) : Program :=
  prepCode ++ (logWrite ++ [.jmpPos 229 target])

/-- The only dependence on placement is the literal in the final jump. -/
def code (pc : ℕ) : Program := initCode ++ iterationCode (pc+3)

@[simp] theorem code_length (pc : ℕ) : (code pc).length = 15 := rfl

theorem code_lower (pc : ℕ) :
    code pc = fragment ctl (lowered initText) pc ++
      (fragment ctl (lowered bodyText) (pc+3) ++ [.jmpPos 229 (pc+3)]) := rfl

theorem jump_target (pc : ℕ) : (code pc)[14]? = some (.jmpPos 229 (pc+3)) := rfl

noncomputable section

variable {F p i target : ℕ} {x : List Bool} {s t : State} {H : Program} {E : Finset ℕ}

theorem jump_prefix (fetch : H[s.pc]? = some (.jmpPos 229 target)) :
    WritePrefix H s 1 E := by
  intro k hk u hu _ op hop a hit
  obtain rfl := Nat.lt_one_iff.mp hk
  obtain rfl := (PMF.mem_support_pure_iff ..).mp hu
  obtain rfl := Option.some.inj (hop.symm.trans fetch)
  cases hit

/-- Actual time of the five setup instructions, the two-store macro and
the final jump, including the encoded target even on fall-through. -/
def roundCharge (F p target : ℕ) (x : List Bool) (i : ℕ) : ℕ :=
  prepCharge F p x i + Log.charge F i i (loadBits x i) +
    (9 + addressBits target + addressBits (x.length-i))

/-- Intermediate states expose the actual entry and exit of logWrite. -/
structure Iteration (H : Program) (F p : ℕ) (x : List Bool) (i : ℕ) (s t : State) : Prop where
  path : run H 12 s = PMF.pure t
  live : t.halted = false
  pc : t.pc = if i < x.length then s.pc else s.pc + 12
  result : Logged F p x i t.mem
  writes : WritePrefix H s 12 (pairWrites F i)
  outside : SameOutside (pairWrites F i) s.mem t.mem
  time : t.time = s.time + roundCharge F p s.pc x i
  phases : ∃ u v : State, run H 5 s = PMF.pure u ∧ WritePrefix H s 5 scratch ∧
    Log.Execution H u F (List.range i) u.mem i (loadBits x i) v ∧
    H[v.pc]? = some (.jmpPos 229 s.pc) ∧ t = testState 229 s.pc v

/-- A complete physical iteration at an arbitrary absolute PC. -/
theorem iteration (placed : Placed H s.pc (iterationCode s.pc)) (live : s.halted = false)
    (h : Front F p x i s.mem) (hi : i ≤ x.length) :
    ∃ t : State, Iteration H F p x i s t := by
  obtain ⟨first, rest⟩ := Log.split_placed placed
  obtain ⟨u, path, ulive, upc, ready, frame, pre, utime⟩ := prep_exec h hi live first
  change Placed H (s.pc+5) (logWrite ++ [.jmpPos 229 s.pc]) at rest
  rw [← upc] at rest
  obtain ⟨atLog, atJump⟩ := Log.split_placed rest
  let v := Log.finalState F (List.range i) u i (loadBits x i)
  have e : Log.Execution H u F (List.range i) u.mem i (loadBits x i) v :=
    ready.commit atLog ulive
  have logged := logged_of_execution ready e
  have fetch : H[v.pc]? = some (.jmpPos 229 s.pc) := by
    rw [e.pc]
    exact atJump 0 (by simp)
  have after : run H (5+6) s = PMF.pure v := by rw [run_add, path, PMF.pure_bind, e.run_eq]
  have atBody : At H s.pc (fragment ctl (lowered bodyText) s.pc) :=
    (Log.split_placed (first := prepCode ++ logWrite)
      (rest := [.jmpPos 229 s.pc]) placed).1
  have fl : SameOutside (Log.writes F i i) u.mem v.mem := by
    simpa only [List.length_range] using e.outside
  refine ⟨testState 229 s.pc v, ?_, rfl, ?_, logged, ?_, frame.union_trans fl, ?_,
    ⟨u, v, path, pre, e, fetch, rfl⟩⟩
  · rw [show 12 = (5+6)+1 by decide, run_add, after, PMF.pure_bind]
    exact test_run e.live fetch
  · rw [testState_pc, logged.more, e.pc, upc]
    split <;> split <;> omega
  · exact writePrefix_append after (body_prefix h hi H s rfl live atBody) (jump_prefix fetch)
  · change v.time + (9 + addressBits s.pc + bits (v.mem 229)) = _
    simp only [logged.more, e.time, List.length_range, utime, roundCharge, Nat.add_assoc]
    rfl

/-- An actual write at offset k, witnessed by a supported live state and
the opcode fetched there. -/
def Hit (H : Program) (s : State) (k a : ℕ) : Prop :=
  ∃ u ∈ (run H k s).support, u.halted = false ∧
    ∃ op, H[u.pc]? = some op ∧ writeTarget u.mem op = some a

variable {a k j : ℕ} {u : State}

theorem hit_shift (path : run H j s = PMF.pure u) :
    Hit H s (j+k) a ↔ Hit H u k a := by
  unfold Hit
  rw [run_add, path, PMF.pure_bind]

theorem Hit.mem (hit : Hit H s k a) (pre : WritePrefix H s j E) (hk : k < j) : a ∈ E := by
  obtain ⟨v, hv, hl, op, hop, target⟩ := hit
  exact pre k hk v hv hl op hop a target

theorem not_hit_scratch (pre : WritePrefix H s j scratch) (hk : k < j) (ha : 257 ≤ a) :
    ¬Hit H s k a := by
  intro hit
  have := mem_scratch.mp (hit.mem pre hk)
  omega

theorem log_hit {v : State} (e : Log.Execution H u F (List.range i) u.mem i (loadBits x i) v)
    (hk : k < 6) : Hit H u k a ↔ (Log.targets F i i)[k] = a := by
  constructor
  · rintro ⟨y, hy, _, op, found, hit⟩
    obtain ⟨_, fetch, spec⟩ := e.instruction k hk y hy
    obtain rfl := Option.some.inj (found.symm.trans fetch)
    rw [spec.target, Option.some.injEq] at hit
    interval_cases k <;> simpa [Log.targets] using hit
  · intro hit
    have mem : Log.prefixState F (List.range i) u i (loadBits x i) k ∈ (run H k u).support := by
      rw [e.prefixes k hk.le, PMF.mem_support_pure_iff]
    obtain ⟨hl, fetch, spec⟩ := e.instruction k hk _ mem
    refine ⟨_, mem, hl, _, fetch, ?_⟩
    rw [spec.target, Option.some.injEq]
    interval_cases k <;> simpa [Log.targets] using hit

/-- The only high writes are the data instruction and its journal instruction.
Offsets count from zero, before executing the indicated instruction. -/
theorem Iteration.hit_iff (r : Iteration H F p x i s t) (hk : k < 12) (ha : F ≤ a) :
    Hit H s k a ↔ (k = 5 ∧ a = data F i) ∨ (k = 9 ∧ a = slot F i) := by
  obtain ⟨u, v, path, pre, e, jump, _⟩ := r.phases
  have high := r.result.high.trans ha
  by_cases early : k < 5
  · simp only [iff_false_intro (not_hit_scratch pre early high), false_iff]
    omega
  by_cases last : k = 11
  · subst k
    rw [show 11 = 5+6 by decide, hit_shift path, show 6 = 6+0 by decide, hit_shift e.run_eq]
    have no := not_hit_scratch (jump_prefix jump) (k := 0) (by decide) high
    simp [no]
  obtain ⟨j, hj, rfl⟩ : ∃ j < 6, k = 5+j := ⟨k-5, by omega, by omega⟩
  rw [hit_shift path, log_hit e hj]
  interval_cases j <;> simp [Log.targets, eq_comm] <;> omega

end
end CVPRelease.Install
