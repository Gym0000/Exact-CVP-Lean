import ExactCVP.ReleaseCorrBatchInvariant

/-! # Induction on the unread suffix at the physical back edge -/

namespace CVPRelease.CorrBatch

open LinftySVP.Algorithm (Program State bits)
open LinftySVP.Algorithm.Structured (At testState testState_pc)
open RSA.RAM.Lib.Compose (address_word data_word)
open Spec (Coeff)

variable {m n p q a : ℕ} {d : Params m n} {P : Program} {s : State}
    {x : Coeff n} {xs : List (Coeff n)}

theorem loop_parts (place : At P (d.entry+5) (loop (d.entry+5))) :
    P[d.entry+5]? = some (.jmpPos 104 d.site) ∧
    P[d.entry+6]? = some (.jmpPos 103 d.limit) ∧
    At P d.site (body d.site) ∧
    P[d.site+165]? = some (.jmpPos 103 (d.entry+5)) := by
  have last := place.right
  rw [List.length_append, body_length] at last
  simp only [List.length_cons, List.length_nil, ← Nat.add_assoc] at last
  exact ⟨place.left.left 0 (by simp), place.left.left 1 (by simp),
    place.left.right, last 0 (by simp)⟩

theorem guard_step {E : Finset ℕ} (place : At P (d.entry+5) (loop (d.entry+5)))
    (entry : s.pc = d.entry+5) (live : s.halted = false)
    (h : Pending d p q a xs s.mem) :
    Segment d P s (testState 104 d.site s) 1 1 d.unit E := by
  have room := h.room
  have counts := h.counts
  apply Segment.jump live
  · rw [entry]
    exact (loop_parts place).1
  · unfold Params.site Params.limit
    omega
  · omega
  · rw [h.cur.left]
    exact data_word (d.window_rows (by omega))

theorem loop_done (place : At P (d.entry+5) (loop (d.entry+5)))
    (entry : s.pc = d.entry+5) (live : s.halted = false)
    (h : Pending d p q a [] s.mem) : ∃ k z, LoopRun d P p q a [] s z k := by
  let y := testState 104 d.site s
  let z := testState 103 d.limit y
  have zero : s.mem 104 = 0 := by simpa using h.cur.left
  have pc : y.pc = d.entry+6 := by simp [y, testState_pc, zero, entry]
  have one : y.mem 103 = 1 := h.cur.one
  have room := h.room
  have guard := guard_step (E := d.footprint q 0) place entry live h
  have jump : Segment d P y z 1 1 d.unit (d.footprint q 0) := by
    apply Segment.jump guard.live
    · rw [pc]
      exact (loop_parts place).2.1
    · exact le_rfl
    · omega
    · rw [one]
      exact address_word (i := 1) (by omega)
  have path := guard.join jump
  have total : Segment d P s z 2 (d.loopSteps 0) (d.loopTime 0)
      (d.footprint q ((d.survivors []).length*n)) := by
    simpa [Params.loopSteps, Params.loopTime, Params.survivors, CVP.NearTable.survivors,
      two_mul] using path
  refine ⟨2, z, total, ?_, h.resident, ?_, Rows.nil _ _,
    protected_of_writes h total.writes, .nil h.cur entry rfl⟩
  · simp [z, testState_pc, one]
  · simpa [Params.survivors, CVP.NearTable.survivors] using
      (show Cursors p 0 q a z.mem from h.cur)

theorem loop_cost (d : Params m n) (k : ℕ) :
    d.loopSteps (k+1) = 1+d.bodySteps+1+d.loopSteps k ∧
    d.loopTime (k+1) = d.unit+d.bodyTime+d.unit+d.loopTime k := by
  unfold Params.loopSteps Params.loopTime
  constructor <;> rw [Nat.succ_mul k] <;> omega

/-- One positive test, the complete load/call/emit, and a jump back.
The recursive hypothesis is used with the new physical memory. -/
theorem loop_more (place : At P (d.entry+5) (loop (d.entry+5)))
    (entry : s.pc = d.entry+5) (live : s.halted = false)
    (h : Pending d p q a (x::xs) s.mem)
    (hu : ∀ y ∈ d.us, ∀ i, bits (y i) ≤ d.v)
    (rest : ∀ {p q a : ℕ} {s : State}, s.pc = d.entry+5 → s.halted = false →
      Pending d p q a xs s.mem → ∃ k z, LoopRun d P p q a xs s z k) :
    ∃ k z, LoopRun d P p q a (x::xs) s z k := by
  let y := testState 104 d.site s
  have pos : 0 < s.mem 104 := by rw [h.cur.left, List.length_cons]; omega
  have pc : y.pc = d.site := by rw [testState_pc, ite_eq_left pos]
  have room := h.room
  obtain ⟨_, _, atBody, atBack⟩ := loop_parts place
  obtain ⟨i, v, visit⟩ := one_root atBody pc rfl h.resident h.cur h.counts h.buffers
    (rows_cons.mp h.input).1 (h.width x List.mem_cons_self) hu
  let w := testState 103 (d.entry+5) v
  have one := visit.after.one
  have backPC : w.pc = d.entry+5 := by
    rw [testState_pc, ite_eq_left (show 0 < v.mem 103 by omega)]
  have next : Pending d (p+n) (q+d.taken x*n) (a+d.taken x) xs w.mem :=
    Pending.step (s := y) (z := v) h visit
  obtain ⟨j, z, tail⟩ := rest backPC rfl next
  let len := (d.survivors (x::xs)).length*n
  have sum : (d.survivors (x::xs)).length = d.taken x+(d.survivors xs).length := by
    rw [d.survivors_cons, List.length_append]
  have split : len = d.taken x*n + (d.survivors xs).length*n := by
    unfold len
    rw [sum, Nat.add_mul]
  have guard := guard_step (E := d.footprint q len) place entry live h
  have back : Segment d P v w 1 1 d.unit (d.footprint q len) := by
    apply Segment.jump visit.live
    · rw [visit.pc]
      exact atBack
    · unfold Params.limit
      omega
    · omega
    · rw [one]
      exact address_word (i := 1) (by omega)
  have first := visit.toSegment.enlarge
    (d.subrange (p := q) (b := len) le_rfl (by omega))
  have last := tail.toSegment.enlarge
    (d.subrange (p := q) (b := len) (by omega) (by omega))
  have path := ((guard.join first).join back).join last
  have total : Segment d P s z (1+i+1+j) (d.loopSteps (x::xs).length)
      (d.loopTime (x::xs).length) (d.footprint q len) := by
    rw [List.length_cons, (loop_cost d xs.length).1, (loop_cost d xs.length).2]
    exact path
  refine ⟨_, z, total, tail.pc, tail.ready, ?_, ?_, protected_of_writes h total.writes,
    .cons entry visit tail.protectedRows tail.visits⟩
  · rw [List.length_cons, Nat.succ_mul, sum, Nat.add_mul,
      show p+(xs.length*n+n) = p+n+xs.length*n by omega, ← Nat.add_assoc q, ← Nat.add_assoc a]
    exact tail.after
  · rw [d.survivors_cons]
    have kept : Rows z.mem q (d.out x) :=
      tail.protectedRows.rows tail.law h.buffers.output le_rfl visit.output
    exact kept.join tail.output

/-- A runtime-counted loop with one static correction site. No instruction
in its image depends on the list, its length, or the outcomes. -/
theorem run_loop (place : At P (d.entry+5) (loop (d.entry+5)))
    (entry : s.pc = d.entry+5) (live : s.halted = false)
    (h : Pending d p q a xs s.mem) (hu : ∀ y ∈ d.us, ∀ i, bits (y i) ≤ d.v) :
    ∃ k z, LoopRun d P p q a xs s z k := by
  induction xs generalizing p q a s with
  | nil => exact loop_done place entry live h
  | cons x xs ih => exact loop_more place entry live h hu (fun e l v => ih e l v)

end CVPRelease.CorrBatch
#print axioms CVPRelease.CorrBatch.run_loop
