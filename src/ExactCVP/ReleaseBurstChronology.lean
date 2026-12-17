import ExactCVP.ReleaseBurstBatch

/-! Instantiating the burst interface at the occurrences of a root scan.
This is a logical list of requests. No list materialization, side-array
append or outer scheduling code is part of the machine text. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Burst

variable {w : Window} {u p m B q k n : ℕ} {right : Bool} {i j : Fin u}
variable {a v : Memory} {row : Array (Fin u)} {xs : List (Fin u)}

variable {L C : ℕ} {P : Program} {s : State} {E : Finset ℕ}

/-- The most direct single-event contract for the parent. -/
theorem arrive_run {r : Chronology.Rows u}
    (lay : Layout w p (opposite r right).size q B)
    (input : Input p (opposite r right) i right B q a)
    (wide : Fits w i ((opposite r right).toList.take B)) :
    let hit := (r.arrive right i B).2
    Runs w burst a (ticks hit.reads) (footprint q hit.reads)
      (fun v => Fixed p (opposite r right).size i right v ∧ RowAt v p (opposite r right) ∧
        Return B q hit.reads v ∧ WordsAt v q (encode hit.out)) := by
  have read : (r.arrive right i B).2.reads = min B (opposite r right).size := by
    rw [arrive_eq, visit_eq]
  intro hit
  have path := burst_run lay input wide
  rw [← read] at path
  exact path.result (fun _ _ h => ⟨h.saved,h.data,h.arrive⟩)

/-- Associate an actual opposite-row pointer to each occurrence. -/
def requests (a : Chronology.Layout u) (side : Fin u → Bool) (pointer : Fin u → ℕ) :
    ℕ → (Fin u → Chronology.Rows u) → List (Fin u) → List (Request u)
  | 0, _, _ => []
  | _+1, _, [] => []
  | b+1, rows, x :: rest =>
    let r := rows (a.addr x)
    let hit := r.arrive (side x) x (b+1)
    Request.ofRows (pointer x) r x (side x) ::
      requests a side pointer (b+1-hit.2.reads) (Function.update rows (a.addr x) hit.1) rest

theorem requests_spec (a : Chronology.Layout u) (side : Fin u → Bool) (pointer : Fin u → ℕ)
    (B : ℕ) (rows : Fin u → Chronology.Rows u) (is : List (Fin u)) :
    let es := requests a side pointer B rows is
    let report := Chronology.rootScan a side B rows is
    output B es = report.out ∧ used B es = report.partners ∧ es.length = report.events := by
  induction is generalizing B rows with
  | nil => cases B <;> simp [requests, output, used, counts, Chronology.rootScan,
      Chronology.Report.zero]
  | cons x rest ih =>
    cases B with
    | zero => simp [requests, output, used, counts, Chronology.rootScan, Chronology.Report.zero]
    | succ b =>
      let hit := (rows (a.addr x)).arrive (side x) x (b+1)
      obtain ⟨out,reads⟩ := Request.ofRows_eq (rows (a.addr x)) (side x) x (b+1) (pointer x)
      obtain ⟨tail,charge,len⟩ := ih (b+1-hit.2.reads) (Function.update rows (a.addr x) hit.1)
      simp only [hit] at tail charge len
      simp only [requests, output, used_cons, List.length_cons, Chronology.rootScan,
        Chronology.rootStep, Chronology.Report.step, out, reads, tail, charge, len, Nat.add_comm 1,
        and_self]

/-- The full clock and output conclusion conditional only on the external
scan providing the entry and inter-call paths of `Calls`. -/
theorem rootScan_bursts (layout : Chronology.Layout u) (side : Fin u → Bool)
    (pointer : Fin u → ℕ) (rows : Fin u → Chronology.Rows u) (is : List (Fin u))
    (h : Calls w L P E (requests layout side pointer B rows is) B q s C)
    (sep : Disjoint E (rg q (3*B))) :
    let report := Chronology.rootScan layout side B rows is
    ∃ z t, t ≤ C ∧ Batch w L P E (requests layout side pointer B rows is) B q s z t ∧
      Span w L P s z (8*report.events + 20*report.partners + t) ∧
      WordsAt z.mem q (encode report.out) ∧
      Cursor (B-report.partners) (q+3*report.partners) z.mem ∧
      z.time ≤ s.time + w.unit L * (8*is.length + 20*B + C) := by
  obtain ⟨out,partners,events⟩ := requests_spec layout side pointer B rows is
  obtain ⟨z,t,le,batch,_,time⟩ := h.run sep
  have span := batch.span
  rw [bill_eq,partners,events] at span
  have length := (Chronology.rootScan_visits layout side B rows is).1
  rw [events] at time
  refine ⟨z,t,le,batch,span,?_,?_,time.trans ?_⟩
  · rw [← out]
    exact batch.out
  · rw [← partners]
    exact batch.cursor
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left _
      (by omega)) _

end CVPRelease.Burst

