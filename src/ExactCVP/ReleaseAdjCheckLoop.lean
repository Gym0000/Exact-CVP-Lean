import ExactCVP.ReleaseAdjCheckBlocks

/-! # The strict comparison and the whole countdown -/

namespace CVPRelease.AdjCheck

open LinftySVP.Algorithm (bits addressBits Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open Edge (ExactRun)

variable {n a w k : ℕ} {s : Memory} {C : Cache n} {W : Window}

def checkWrites : Finset ℕ := {30,220,256}

/-- On a nonpositive difference the flag and previous witness survive,
including when a later row passes after an earlier failure. -/
theorem Verdict.pass {j : Fin n} (h : Verdict C j.val s) (good : gap C j ≤ 0) :
    Verdict C (j.val+1) s := by
  have eq : scan C (j.val+1) = scan C j.val := by simp [scan_step, good]
  refine ⟨by rw [eq, h.flag], ?_⟩
  rw [eq]
  intro bad
  obtain ⟨i, hi, pos, failure, later⟩ := h.witness bad
  refine ⟨i, Nat.lt_succ_of_lt hi, pos, failure, fun t ht lt => ?_⟩
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with e|e
  · exact (Fin.ext e : t = j).symm ▸ good
  · exact later t ht e

theorem reject_exact (lay : Layout W a n w) (j : Fin n) (eq : j.val + k = n)
    (count : s 210 = (n : ℤ)) (left : s 20 = (k : ℤ)) (bad : 0 < gap C j) :
    ∃ u, ExactRun W (block rejectOps) s u 2 checkWrites ∧ Verdict C (j.val+1) u := by
  have room := lay.room
  have wn : addressBits n ≤ (W.env 0).width := address_word lay.count
  have wk : addressBits k ≤ (W.env 0).width :=
    address_word (i := k) (by have := lay.count; omega)
  have safe : safeBlock W rejectOps s := by
    simp [rejectOps, safeBlock, safeOp, Named.Op.lower, instruction, operands,
      memoryAddresses, count, left, wn, wk, show bits (0 : ℤ) = 0 from rfl]
    omega
  have wr : writesIn checkWrites rejectOps s := by
    simp [rejectOps, writesIn, Named.Op.lower, writeAddress, checkWrites]
  refine ⟨_, ExactRun.ofBlock rejectOps safe wr, ?_, ?_⟩
  · simp [rejectOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, scan_step,
      not_le.mpr bad]
  · intro _
    refine ⟨j, Nat.lt_succ_self _, ?_, bad, fun i h l => by omega⟩
    simp [rejectOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, count, left]
    omega

/-- Both branches cost three ticks. A positive gap sets the result to zero
and saves the new index. The skip path pays for its control transfer. -/
theorem check_exact (lay : Layout W a n w) (fit : Fits w C) (j : Fin n) (eq : j.val+k = n)
    (count : s 210 = (n : ℤ)) (left : s 20 = (k : ℤ))
    (diff : s 28 = gap C j) (v : Verdict C j.val s) :
    ∃ u, ExactRun W checkText s u 3 checkWrites ∧ Verdict C (j.val+1) u := by
  have width : bits (s 28) ≤ (W.env 0).width := by
    rw [diff]
    exact (gap_bits fit j).trans lay.width
  by_cases on : 0 < s 28
  · obtain ⟨u, path, result⟩ := reject_exact lay j eq count left (C := C) (diff ▸ on)
    have tr : Build.Trace W checkWrites (block rejectOps) s u 2 :=
      ⟨path.steps, path.frame, path.writes⟩
    have yes := tr.ifPos (r := r[28]) (b := .skip) on lay.room width
    exact ⟨_, ⟨yes.steps, yes.frame, yes.writes⟩, result⟩
  · have no := Build.Trace.ifNonpos (r := r[28]) (a := block rejectOps) on lay.room width
      (by decide : ctl ∈ checkWrites) (Build.Trace.skip W checkWrites s)
    have good : gap C j ≤ 0 := by rw [← diff]; exact le_of_not_gt on
    refine ⟨_, ⟨no.steps, no.frame, no.writes⟩, (v.pass good).keep ?_ ?_⟩ <;>
      simp [Finsupp.update_apply, show ctl = 256 from rfl]

theorem iteration (lay : Layout W a n w) (fit : Fits w C) (hk : k < n)
    (h : Tracking a C (k+1) s) :
    ∃ u, ExactRun W body s u 14 writes ∧ Tracking a C k u := by
  let j : Fin n := ⟨n-(k+1),by omega⟩
  have next : j.val+1 = n-k := by dsimp [j]; omega
  have cur : Cursor a C j.val (k+1) s := h.cursor
  obtain ⟨x, first, d, b, diff⟩ := fetch_row lay fit h.data j cur
  have curX : Cursor a C j.val (k+1) x :=
    cur.keep (fun r _ _ => first.frame r (by
      simp only [fetchWrites, Finset.mem_insert, Finset.mem_singleton]; omega))
  have vX : Verdict C j.val x :=
    h.verdict.keep (first.frame 30 (by decide)) (first.frame 220 (by decide))
  obtain ⟨y, test, result⟩ := check_exact lay fit j (by omega)
    ((first.frame 210 (by decide)).trans h.data.count) curX.left diff vX
  have curY : Cursor a C j.val (k+1) y :=
    curX.keep (fun r _ _ => test.frame r (by
      simp only [checkWrites, Finset.mem_insert, Finset.mem_singleton]; omega))
  obtain ⟨u, last, done⟩ := advance_exact lay fit j hk curY
    ((test.frame 26 (by decide)).trans d) ((test.frame 27 (by decide)).trans b)
  have run := (first.enlarge (by decide : fetchWrites ⊆ writes)).seq
    ((test.enlarge (by decide : checkWrites ⊆ writes)).seq
      (last.enlarge (by decide : advanceWrites ⊆ writes)))
  have out := result.keep (last.frame 30 (by decide)) (last.frame 220 (by decide))
  rw [next] at done out
  exact ⟨u, run, h.data.keep lay.high run.frame, done, out⟩

/-- The scan runs on any materialized cache. Full rank and representation
are needed only to identify the Boolean with the rational check. -/
theorem scan_exact (lay : Layout W a n w) (fit : Fits w C) (h : Input a C s) :
    ∃ u, ExactRun W text s u (ticks n) writes ∧ Input a C u ∧ Verdict C n u ∧ u ctl = 1 := by
  obtain ⟨x, start, init⟩ := init_exact lay h
  obtain ⟨u, loop, out, ctrl⟩ := ExactRun.countdown (r := r[20]) (b := body)
    (I := Tracking a C) (E := writes) (ticks := 14) lay.room (by decide) lay.count
    (fun _ _ inv => inv.cursor.left) (fun _ _ inv => inv.control lay.high)
    (fun _ _ hk inv => iteration lay fit hk inv) init
  exact ⟨u, start.seq loop, out.data, out.verdict, ctrl⟩

#print axioms reject_exact
#print axioms check_exact
#print axioms iteration
#print axioms scan_exact
end CVPRelease.AdjCheck
