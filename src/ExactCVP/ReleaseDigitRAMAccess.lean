import ExactCVP.ReleaseDigitRAMPlaced

/-! # Exact classification of all indirect memory traffic -/

namespace CVPRelease.DigitRAM

open LinftySVP.Algorithm (Program State run)
open LinftySVP.Layered.Main (Window)
open Edge (loopLog)
open Chunks (Access indirect)
open Backsolve (digits)

variable {W : Window} {out n a L k : ℕ} {P : Program} {s z : State} {e : Access}

private theorem isolated_store {x : Access}
    (h : (List.replicate 7 none ++ (some x :: List.replicate 7 none))[k]? = some (some e)) :
    k = 7 ∧ e = x := by
  by_cases lo : k < 7
  · rw [List.getElem?_append_left (by simpa using lo)] at h
    have := List.mem_of_getElem? h
    simp at this
  rw [List.getElem?_append_right (by simp; omega), List.length_replicate] at h
  generalize ht : k-7 = j at h
  cases j with
  | zero => exact ⟨by omega, (Option.some.inj (Option.some.inj h)).symm⟩
  | succ j =>
    rw [List.getElem?_cons_succ] at h
    have := List.mem_of_getElem? h
    simp at this

private theorem loop_store (j : ℕ) (hj : j ≤ n)
    (h : (loopLog (fun i : Fin n => bodyLog out a i.rev) j hj)[k]? = some (some e)) :
    ∃ i : Fin n, 15*(n-j) + k = 15*i.val + 7 ∧
      e = .write (out+i.val) (digits n a i) := by
  induction j generalizing k with
  | zero =>
    have := List.mem_of_getElem? h
    simp [loopLog] at this
  | succ j ih =>
    let i := (⟨j, hj⟩ : Fin n).rev
    let pass := List.replicate 7 none ++
      (some (Access.write (out+i.val) (digits n a i)) :: List.replicate 7 none)
    have len : pass.length = 15 := rfl
    change (pass ++ loopLog (fun r : Fin n => bodyLog out a r.rev) j
      (Nat.le_of_succ_le hj))[k]? = some (some e) at h
    by_cases early : k < pass.length
    · rw [List.getElem?_append_left early] at h
      obtain ⟨atStore, value⟩ := isolated_store h
      have pos : i.val = n-(j+1) := by simp [i, Fin.rev]
      exact ⟨i, by omega, value⟩
    · rw [List.getElem?_append_right (le_of_not_gt early)] at h
      obtain ⟨r, idx, value⟩ := ih _ h
      exact ⟨r, by omega, value⟩

theorem log_access_iff :
    (accessLog out n a)[k]? = some (some e) ↔
      ∃ i : Fin n, k = 15*i.val+14 ∧ e = .write (out+i.val) (digits n a i) := by
  constructor
  · intro h
    rw [accessLog] at h
    by_cases early : k < 7
    · rw [List.getElem?_append_left (by simpa using early)] at h
      have := List.mem_of_getElem? h
      simp at this
    rw [List.getElem?_append_right (by simp; omega), List.length_replicate] at h
    obtain ⟨i, idx, value⟩ := loop_store n le_rfl h
    exact ⟨i, by omega, value⟩
  · rintro ⟨i, rfl, rfl⟩
    rw [← storeTick_eq]
    exact log_slot out a i

/-- At all other ticks neither an indirect read nor an indirect write is
possible. The single store per index includes negative and zero payloads. -/
theorem Execution.indirect_iff (h : Execution W L out n a P s z)
    (hk : k < ticks n) (v : State) (hv : v ∈ (run P k s).support) (x : Access) :
    indirect v.mem P[v.pc]? = some x ↔
      ∃ i : Fin n, k = 15*i.val+14 ∧ x = .write (out+i.val) (digits n a i) := by
  have lt : k < (accessLog out n a).length := by rw [log_length]; exact hk
  rw [h.accesses _ lt v hv, ← log_access_iff, List.getElem?_eq_getElem lt, Option.some.injEq]

#print axioms log_access_iff
#print axioms Execution.indirect_iff

end CVPRelease.DigitRAM
