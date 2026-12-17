import ExactCVP.ReleaseBurstLoop

/-! End-to-end correctness. The stronger prefix theorem accepts completely
unspecified memory at all partners beyond the cut. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Burst

variable {w : Window} {u p m B q k n : ℕ} {right : Bool} {i j : Fin u}
variable {a v : Memory} {row : Array (Fin u)} {xs : List (Fin u)}

/-- The physical implementation only needs the selected prefix to be resident.
The length register still contains the full row length m. -/
theorem prefix_checked (lay : Layout w p m q B) (args : Args p m i right B q a)
    (len : xs.length = min B m) (ids : WordsAt a p (Radix.encode xs)) (wide : Fits w i xs) :
    Checked w burst a (schedule p q (min B m)) (footprint q (min B m))
      (Finished p m i right B q 0 xs) := by
  rw [← len]
  refine (setup_checked lay.room lay.rows lay.quota args).seq
    (remaining p q xs.length) startup_footprint ?_
  intro b fr s
  have data : WordsAt b p (Radix.encode xs) := by
    apply wordsAt_frame ids fr
    apply Disjoint.mono_left startup_sub
    apply Finset.disjoint_left.mpr
    intro x reg mem
    rw [mem_regs] at reg
    have := lay.src
    have := (mem_rg.mp mem).1
    omega
  exact loop_checked lay (Nat.zero_le _) s len data wide

theorem burst_checked (lay : Layout w p row.size q B) (input : Input p row i right B q a)
    (wide : Fits w i (row.toList.take B)) :
    Checked w burst a (schedule p q (min B row.size)) (footprint q (min B row.size))
      (Result p row i right B q) := by
  have len : (row.toList.take B).length = min B row.size := by simp
  refine (prefix_checked lay input.args len (input.data.take B) wide).mono (Finset.Subset.refl _) ?_
  intro b fr h
  have saved := input.keep lay (min_le_left _ _) (fr.mono footprint_sub)
  have finalState := h.finalState
  rw [len, Nat.zero_add] at finalState
  refine ⟨saved.1, saved.2, ⟨finalState.count,finalState.quota,finalState.ptr⟩, ?_, h.ctrl⟩
  rw [visit_eq]
  exact h.out

/-- Exact instruction count, the final frame and every earlier write. -/
theorem burst_exact (lay : Layout w p row.size q B) (input : Input p row i right B q a)
    (wide : Fits w i (row.toList.take B)) :
    Slots.Exact w burst a (ticks (min B row.size)) (footprint q (min B row.size))
      (Result p row i right B q) := by
  have path := (burst_checked lay input wide).path
  rwa [schedule_length] at path

/-- The library ABI with the tight footprint, even when capacity is zero. -/
theorem burst_run (lay : Layout w p row.size q B) (input : Input p row i right B q a)
    (wide : Fits w i (row.toList.take B)) :
    Runs w burst a (ticks (min B row.size)) (footprint q (min B row.size))
      (Result p row i right B q) :=
  (burst_exact lay input wide).runs

theorem burst_trace (lay : Layout w p row.size q B) (input : Input p row i right B q a)
    (wide : Fits w i (row.toList.take B)) :
    TraceIn burst a (schedule p q (min B row.size)) :=
  (burst_checked lay input wide).trace

/-- A convenient uniform footprint for a surrounding program. -/
theorem footprint_budget (q B m : ℕ) : footprint q (min B m) ⊆ writes q B :=
  footprint_sub.trans (Finset.union_subset_union (Finset.Subset.refl _)
    (rg_mono (Nat.mul_le_mul_left 3 (min_le_left _ _))))

theorem burst_budget (lay : Layout w p row.size q B) (input : Input p row i right B q a)
    (wide : Fits w i (row.toList.take B)) :
    Runs w burst a (20 * (1 + min B row.size)) (writes q B) (Result p row i right B q) :=
  (burst_run lay input wide).mono (footprint_budget ..) (ticks_linear _) (fun _ _ h => h)

/-- Pointwise decoding of the packed three-word format. -/
theorem get_hit {hs : List (Chronology.Hit u)}
    (h : WordsAt v q (encode hs)) (hk : k < hs.length) :
    v (q+3*k) = (hs[k].1.val : ℤ) ∧ v (q+3*k+1) = (hs[k].2.1.val : ℤ) ∧
      v (q+3*k+2) = (hs[k].2.2.val : ℤ) := by
  induction hs generalizing k q with
  | nil => simp at hk
  | cons hit hs ih =>
    change WordsAt v q ((hit.1.val : ℤ) :: (hit.2.1.val : ℤ) :: (hit.2.2.val : ℤ) :: encode hs) at h
    rw [wordsAt_cons, wordsAt_cons, wordsAt_cons] at h
    cases k with
    | zero => exact ⟨h.1,h.2.1,h.2.2.1⟩
    | succ k =>
      rw [show q+3*(k+1) = q+1+1+1+3*k by omega]
      exact ih h.2.2.2 (by simpa using hk)

theorem Result.hit (r : Result p row i right B q v) (hk : k < min B row.size) :
    let h := make right i (row[k]'(by omega))
    v (q+3*k) = (h.1.val : ℤ) ∧ v (q+3*k+1) = (h.2.1.val : ℤ) ∧
      v (q+3*k+2) = (h.2.2.val : ℤ) := by
  have data := r.out
  rw [visit_eq] at data
  have e := get_hit data (k := k) (by simpa using hk)
  simp only [List.getElem_map, List.getElem_take, Array.getElem_toList] at e
  exact e

theorem Result.arrive {r : Chronology.Rows u} (h : Result p (opposite r right) i right B q v) :
    Return B q (r.arrive right i B).2.reads v ∧
      WordsAt v q (encode (r.arrive right i B).2.out) := by
  rw [arrive_eq]
  refine ⟨?_,h.out⟩
  rw [visit_eq]
  exact h.ret

end CVPRelease.Burst

