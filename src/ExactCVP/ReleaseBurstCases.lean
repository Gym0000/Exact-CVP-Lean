import ExactCVP.ReleaseBurstChronology

/-! Boundary theorems for empty and clipped loops. In particular, the
zero-iteration execution is valid without any resident row, allocated
destination, high pointer, or width assumption on the incoming ID. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Burst

variable {w : Window} {u p m B q k n : ℕ} {right : Bool} {i j : Fin u}
variable {a v : Memory} {row : Array (Fin u)} {xs : List (Fin u)}

variable {L : ℕ} {P : Program} {s : State}

theorem idle_checked (room : 256 < w.hi) (hm : m ≤ w.hi) (hB : B ≤ w.hi)
    (args : Args p m i right B q a) (empty : B = 0 ∨ m = 0) :
    Checked w burst a (schedule p q 0) startup
      (fun v => Args p m i right B q v ∧ Return B q 0 v ∧ v ctl = 1) := by
  refine (setup_checked room hm hB args).seq [.other,.other,.other] (Finset.Subset.refl _) ?_
  intro b _ h
  have off : ¬0 < b (r[21] : Fin 256).val := by
    change ¬0 < b 21
    rw [h.test, gate]
    split <;> omega
  refine Checked.done (by simp [LocalReg]) off room (h.wide hB) (Finset.mem_insert_self _ _) ?_
  exact ⟨h.ctrl.toArgs,⟨h.ctrl.count,h.ctrl.quota,h.ctrl.ptr⟩,by simp⟩

theorem idle_run (room : 256 < w.hi) (hm : m ≤ w.hi) (hB : B ≤ w.hi)
    (args : Args p m i right B q a) (empty : B = 0 ∨ m = 0) :
    Runs w burst a 8 startup (fun v => Args p m i right B q v ∧ Return B q 0 v ∧ v ctl = 1) :=
  (idle_checked room hm hB args empty).path.runs

theorem idle_placed (room : 256 < w.hi) (hm : m ≤ w.hi) (hB : B ≤ w.hi)
    (args : Args p m i right B q s.mem) (empty : B = 0 ∨ m = 0) (live : s.halted = false)
    (atPC : At P s.pc (fragment ctl (lowered burst) s.pc))
    (limit : s.pc + (lowered burst).size ≤ L) :
    ∃ z, Groups.Returned w L P s burst 8 startup
      (fun v => Args p m i right B q v ∧ Return B q 0 v ∧ v ctl = 1) z 8 ∧
      Recorded P s [.other,.other,.other,.other,.other,.other,.other,.other] ∧
      AtSteps P 8 s (fun mem op => ∀ x ∈ readCells mem op, x ≤ 256) := by
  have h := idle_checked room hm hB args empty
  obtain ⟨z,ret⟩ := h.path.placed live atPC limit
  have trace := h.trace P s rfl live atPC
  exact ⟨z,ret,trace,trace.readBound.empty⟩

/-- Strict clipping. No representation premise for the m-B suppressed
words appears here. The trace and the run still use the full m in 201. -/
theorem clipped (lay : Layout w p m q B) (cut : B < m) (args : Args p m i right B q a)
    (len : xs.length = B) (ids : WordsAt a p (Radix.encode xs)) (wide : Fits w i xs) :
    Runs w burst a (ticks B) (footprint q B)
      (fun v => Return B q B v ∧ v 204 = 0 ∧ WordsAt v q (encode (xs.map (make right i)))) ∧
    TraceIn burst a (schedule p q B) := by
  have h := prefix_checked lay args (len.trans (min_eq_left cut.le).symm) ids wide
  rw [min_eq_left cut.le] at h
  have path := h.path
  rw [schedule_length] at path
  refine ⟨path.runs.result ?_,h.trace⟩
  intro b _ r
  have last := r.finalState
  rw [len,Nat.zero_add] at last
  exact ⟨⟨last.count,last.quota,last.ptr⟩,by simp [last.quota],r.out⟩

/-- Row exhaustion with possibly unused quota. -/
theorem full_row (lay : Layout w p row.size q B) (enough : row.size ≤ B)
    (input : Input p row i right B q a) (wide : Fits w i row.toList) :
    Runs w burst a (ticks row.size) (footprint q row.size)
      (fun v => Return B q row.size v ∧ RowAt v p row ∧
        WordsAt v q (encode (row.toList.map (make right i)))) := by
  have take : row.toList.take B = row.toList := List.take_of_length_le (by simpa using enough)
  have h := burst_run lay input (by rwa [take])
  rw [min_eq_right enough] at h
  refine h.result ?_
  intro b _ r
  have ret := r.ret
  have out := r.out
  rw [min_eq_right enough] at ret
  rw [visit_eq,take] at out
  exact ⟨ret,r.data,out⟩

end CVPRelease.Burst

