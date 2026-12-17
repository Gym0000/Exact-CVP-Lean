import ExactCVP.ReleaseTransportAccess

/-!
# Boundary executions in a host with a destructive continuation

All fixtures start with an arbitrary sparse memory. The next instruction
overwrites the public tag so even a single extra tick is observable.
-/

namespace CVPRelease.Transport.Boundary

open LinftySVP.Algorithm (Program State Memory init run run_add run_one step_const constState
  WellFormed)
open LinftySVP.Algorithm.Structured (At)
open Spec (Coeff)

def front : Program := [.const 0 7, .const 1 (-9), .const 2 5]
def host : Program := front ++ program 3 ++ [.const 200 (-7)]

theorem here : At host 3 (program 3) := placement front [.const 200 (-7)]

theorem next : host[57]? = some (.const 200 (-7)) := by
  have len : (front ++ program 3).length = 57 := by
    rw [List.length_append, program_length]
    rfl
  rw [host, List.getElem?_append_right len.le, len]
  rfl

/-- Supply only the five mandated live words. -/
noncomputable def headers (m : Memory) (n L base src dst : ℕ) : Memory :=
  ((((m.update 240 n).update 242 L).update 245 base).update 202 src).update 204 dst

theorem outside {a : ℕ} (hi : 257 ≤ a) (m : Memory) (n L base src dst : ℕ) :
    headers m n L base src dst a = m a := by
  simp [headers, Finsupp.update_apply, show a ≠ 240 by omega, show a ≠ 242 by omega,
    show a ≠ 245 by omega, show a ≠ 202 by omega, show a ≠ 204 by omega]

/-- Nonzero entry clock and deliberately stale peak metadata. -/
noncomputable def caller (m : Memory) : State :=
  { init m with pc := 3, time := 1000, peak := 0 }

theorem caller_mem (m : Memory) : (caller m).mem = m := rfl

theorem next_tick {s t : State} {k : ℕ} (path : run host k s = PMF.pure t)
    (pc : t.pc = 57) (live : t.halted = false) :
    ∃ v, run host (k+1) s = PMF.pure v ∧ v.mem 200 = -7 := by
  have fetch : host[t.pc]? = some (.const 200 (-7)) := pc.symm ▸ next
  refine ⟨constState t 200 (-7), ?_, ?_⟩
  · rw [run_add, path, PMF.pure_bind, run_one, step_const _ _ _ _ live fetch]
  · change (t.mem.update 200 (-7)) 200 = -7
    simp

/-- Zero length, zero payload width and three coincident empty buffers at
the minimal base. No indirect memory instruction executes on this path. -/
theorem empty (dirty : Memory) :
    let s := caller (headers dirty 0 0 258 258 258)
    ∃ t, run host 31 s = PMF.pure t ∧ t.pc = 57 ∧ t.halted = false ∧ WellFormed t ∧
      t.mem 200 = 1 ∧ t.mem 202 = 258 ∧ t.mem 203 = 0 ∧ t.mem 204 = (pointer 0 258 0 : ℤ) ∧
      (∀ a ≥ 257, t.mem a = dirty a) ∧
      (∀ j < 31, ∀ v ∈ (run host j s).support, Chunks.indirect v.mem host[v.pc]? = none) ∧
      ∃ v, run host 32 s = PMF.pure v ∧ v.mem 200 = -7 := by
  intro s
  have entry : Entry 0 0 258 258 258 (0 : Tiny.Change 0) (fun i => Fin.elim0 i) s.mem := by
    refine ⟨?_, ?_, ?_, ?_, ?_, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩ <;>
      simp [s, caller_mem, headers, Finsupp.update_apply]
  obtain ⟨t, r⟩ := placed (s := s) entry rfl here
  have pc : t.pc = 57 := r.pc
  have path : run host 31 s = PMF.pure t := r.run_eq
  refine ⟨t, path, pc, r.live, r.well, r.out.flag, r.out.vector, r.out.rank, r.out.scratch,
    ?_, ?_, next_tick path pc r.live⟩
  · intro a ha
    exact (high_frame r.frame ha (by omega)).trans (outside ha ..)
  · intro j hj v hv
    have log : Chunks.Follows host s (List.replicate 31 none) := r.follows
    rw [log j (by simpa using hj) v hv, List.getElem_replicate]

/-- The vector is the second row of this unimodular, asymmetric matrix.
Both source intervals end at the destination. -/
def signedChange : Tiny.Change 2 := !![1, -2; -1, 3]
def candidate : Coeff 2 := ![-1, 3]

noncomputable def overlapping (dirty : Memory) : Memory :=
  let a := (((dirty.update 258 1).update 259 (-2)).update 260 (-1)).update 261 3
  headers a 2 73 258 260 262

theorem signed_entry (dirty : Memory) :
    Entry 73 2 258 260 262 signedChange candidate (overlapping dirty) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_⟩
  all_goals try (solve | simp [overlapping, headers, Finsupp.update_apply])
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [overlapping, headers, Finsupp.update_apply, signedChange]
  · intro i
    fin_cases i <;> simp [overlapping, headers, Finsupp.update_apply, candidate]
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i
    fin_cases i <;> decide

theorem signed_value : Tiny.push signedChange candidate = ![-7, 10] := by
  funext i
  fin_cases i <;> decide

/-- Distinct rank and wire length, a negative result and a product wider
than any input. Register 215 and the next high cell are arbitrary sentinels. -/
theorem signed (dirty : Memory) :
    let s := caller (overlapping dirty)
    ∃ t, run host 101 s = PMF.pure t ∧ t.pc = 57 ∧ t.halted = false ∧
      t.mem 262 = -7 ∧ t.mem 263 = 10 ∧ t.mem 264 = dirty 264 ∧ t.mem 215 = dirty 215 ∧
      t.mem 200 = 1 ∧ t.mem 202 = 262 ∧ t.mem 203 = 2 ∧ t.mem 204 = (pointer 73 262 2 : ℤ) ∧
      ExitFields.Row 73 (fieldBound 73 9) ⟨(![-7, 10] : Coeff 2), t, 101⟩ ∧
      ∃ v, run host 102 s = PMF.pure v ∧ v.mem 200 = -7 := by
  intro s
  obtain ⟨t,r⟩ := placed (s := s) (signed_entry dirty) rfl here
  have pc : t.pc = 57 := r.pc
  have path : run host 101 s = PMF.pure t := r.run_eq
  have image := r.out.image
  have row := r.row
  rw [signed_value] at image row
  refine ⟨t, path, pc, r.live, image 0, image 1, ?_, ?_, r.out.flag, r.out.vector,
    r.out.rank, r.out.scratch, row, next_tick path pc r.live⟩
  · rw [r.frame 264 (by decide)]
    simp [s, caller_mem, overlapping, headers, Finsupp.update_apply]
  · rw [r.frame 215 (by decide)]
    simp [s, caller_mem, overlapping, headers, Finsupp.update_apply]

#print axioms host
#print axioms empty
#print axioms signed_value
#print axioms signed

end CVPRelease.Transport.Boundary
