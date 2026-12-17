import ExactCVP.ReleaseVerdictRead

/-!
# Return from the embedded guest through cleanup

The answer is protected using the cleanup loop's actual indirect write
set. Both segments run in the same caller program. The two clock sums
retain every logged address with its multiplicity.
-/

namespace CVPRelease.Verdict

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib.Compose
open Guest Simulation

variable {P G : Program} {pc F base : ℕ} {g : Memory} {xs : List ℕ}
  {s t : State} {z : Mark}

/-- Exact dynamic fuel, including both jumps of the empty-journal exit. -/
def steps (n : ℕ) : ℕ := 16 + Clear.steps n

theorem steps_eq (n : ℕ) : steps n = 10*n + 18 := by
  unfold steps Clear.steps
  omega

def writes (F : ℕ) (xs : List ℕ) : Finset ℕ :=
  readWrites ∪ Clear.writes F xs.length (Clear.dest F xs)

/-- Below the image the only potential writes are the counter and the
seven readback registers. Above it each write belongs to a recorded pair. -/
theorem writes_cases {a : ℕ} (ha : a ∈ writes F xs) :
    a = 221 ∨ (223 ≤ a ∧ a ≤ 229) ∨
      ∃ j < xs.length, a = slot F j ∨ a = Clear.dest F xs j := by
  rcases Finset.mem_union.mp ha with h | h
  · simp only [readWrites, Finset.mem_insert, Finset.mem_singleton] at h
    exact Or.inr (Or.inl (by omega))
  · obtain ⟨j, hj, hit⟩ := Finset.mem_biUnion.mp h
    simp only [Clear.bodyWrites, Finset.mem_insert, Finset.mem_singleton] at hit
    by_cases indirect : a = slot F j ∨ a = Clear.dest F xs j
    · exact Or.inr (Or.inr ⟨j, Finset.mem_range.mp hj, indirect⟩)
    · omega

theorem writes_below {a : ℕ} (lo : a < F) (ha : a ∈ writes F xs) :
    a = 221 ∨ (223 ≤ a ∧ a ≤ 229) := by
  rcases writes_cases ha with h | h | ⟨j, _, h⟩
  · exact Or.inl h
  · exact Or.inr h
  · unfold slot Clear.dest data at h
    omega

def bill (F pc : ℕ) (g : Memory) (xs : List ℕ) : ℕ :=
  readCost F (g 0) (g 1) +
    Clear.bill F xs.length (pc + readback.length) (Clear.dest F xs)

def budget (F pc : ℕ) (g : Memory) (xs : List ℕ) : ℕ :=
  readBudget F (g 0) (g 1) + Clear.budget F (pc + readback.length) xs

theorem steps_le_bill (F pc : ℕ) (g : Memory) (xs : List ℕ) :
    steps xs.length ≤ bill F pc g xs := by
  apply Nat.add_le_add _ (Clear.steps_le_bill ..)
  unfold readCost compareCost
  omega

theorem bill_budget (F pc : ℕ) (g : Memory) (xs : List ℕ) :
    bill F pc g xs ≤ budget F pc g xs :=
  Nat.add_le_add (readCost_le ..) (Clear.bill_budget ..)

/-- Overhead per journal entry, using the PC at the start of readback. -/
def overhead (F pc n : ℕ) : ℕ :=
  200 * ((n+1) * (7 + addressBits F + addressBits n + addressBits pc))

/-- A sharper bound keeps the coefficient of the actual log potential at two.
Neither signed value is charged again by the clearing loop. -/
theorem bill_linear (F pc : ℕ) (g : Memory) (xs : List ℕ) :
    bill F pc g xs ≤ readBudget F (g 0) (g 1) +
      (overhead F pc xs.length + 2 * logBits F xs) := by
  have price := Clear.bill_le F xs.length (pc + readback.length) (Clear.dest F xs)
  rw [Clear.physicalBits_logBits] at price
  have target : addressBits (pc + readback.length) ≤ addressBits pc + 5 + 1 :=
    Clear.bits_add_le pc 16
  apply Nat.add_le_add (readCost_le ..)
  refine price.trans (Nat.add_le_add_right ?_ _)
  unfold overhead
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  unfold Clear.scale
  omega

/-- Direct cleanup destinations are 221, 223, 225 and 226. All dynamic
destinations are at least F, including repeated and zero-valued writes. -/
theorem clear_avoids_answer (hf : 257 ≤ F) (xs : List ℕ) :
    229 ∉ Clear.writes F xs.length (Clear.dest F xs) := by
  intro hit
  obtain ⟨j, _, hw⟩ := Finset.mem_biUnion.mp hit
  simp only [Clear.bodyWrites, Clear.dest, slot, data, Finset.mem_insert,
    Finset.mem_singleton] at hw
  omega

/-- The intermediate state is retained so the cleanup can be examined or
resumed independently at its actual location. -/
structure Handoff (P : Program) (pc F : ℕ) (g : Memory) (xs : List ℕ)
    (s r t : State) : Prop where
  read : ReadRun P pc F g xs s r
  placed : Placed P r.pc (Clear.code r.pc)
  path : Clear.Path P r t (Clear.steps xs.length)
    (Clear.bill F xs.length r.pc (Clear.dest F xs)) (Clear.writes F xs.length (Clear.dest F xs))
  same : SameOutside (Clear.writes F xs.length (Clear.dest F xs)) r.mem t.mem

/-- Complete charged exit, with no precondition on the two reply cells. -/
structure TailRun (P : Program) (pc F : ℕ) (g : Memory) (xs : List ℕ) (s t : State) : Prop where
  run_eq : run P (steps xs.length) s = PMF.pure t
  live : t.halted = false
  next : t.pc = pc + (code pc).length
  memory : t.mem = Clear.erase F xs.length (LinftySVP.Layered.Main.Impl.Kit.evalBlock ops s.mem)
  answer : t.mem 229 = word (Vote.observe g)
  regs : Regs F 0 t.mem
  clean : Clean F t.mem
  frame : Frame F s.mem t.mem
  same : SameOutside (writes F xs) s.mem t.mem
  prefixWrites : WritePrefix P s (steps xs.length) (writes F xs)
  time : t.time = s.time + bill F pc g xs
  fuel_le : steps xs.length ≤ budget F pc g xs
  bound : t.time ≤ s.time + budget F pc g xs
  handoff : ∃ r, Handoff P pc F g xs s r t

/-- Execute the readback and then the supplied cleanup at the next real PC. -/
theorem run_tail (hf : 257 ≤ F) (live : s.halted = false) (start : s.pc = pc)
    (place : Placed P pc (code pc)) (reg : Regs F xs.length s.mem) (im : Image F g xs s.mem) :
    ∃ t, TailRun P pc F g xs s t := by
  unfold code at place
  obtain ⟨r, read⟩ := run_readback hf live start (Address.placed_left place) reg im
  have atClear : Placed P r.pc (Clear.code r.pc) := by
    rw [read.next]
    exact Address.placed_right place
  obtain ⟨t, path, running, out, mem, frame, regs, clean, pre, same, clock, _, _⟩ :=
    Clear.run_clear hf read.live rfl atClear read.regs read.image
  have elapsed : t.time = s.time + bill F pc g xs := by
    rw [clock, read.time, read.next, Nat.add_assoc]
    rfl
  have bound := bill_budget F pc g xs
  refine ⟨t, ?_, running, ?_, ?_, ?_, regs, clean, read.frame.trans frame,
    read.same.union_trans same, ?_, elapsed, (steps_le_bill ..).trans bound,
    elapsed.le.trans (Nat.add_le_add_left bound _),
    r, read, atClear, ⟨path, running, clock, pre⟩, same⟩
  · rw [steps, run_add, read.run_eq, PMF.pure_bind, path]
  · rw [out, read.next, code, List.length_append, Nat.add_assoc]
  · rw [mem, read.memory]
  · exact (same 229 (clear_avoids_answer hf xs)).trans read.answer
  · exact writePrefix_append read.run_eq
      (writePrefix_mono read.writes Finset.subset_union_left)
      (writePrefix_mono pre Finset.subset_union_right)

/-- Once stored, the decision remains available even partway through cleanup. -/
theorem TailRun.answer_during (h : TailRun P pc F g xs s t) (hf : 257 ≤ F)
    {j : ℕ} (hj : j ≤ Clear.steps xs.length) {u : State}
    (hu : u ∈ (run P (16 + j) s).support) : u.mem 229 = word (Vote.observe g) := by
  obtain ⟨r, mid⟩ := h.handoff
  rw [run_add, mid.read.run_eq, PMF.pure_bind] at hu
  exact (mid.path.writes.frame j hj u hu 229 (clear_avoids_answer hf xs)).trans mid.read.answer

/-- The caller, the base and the constant one survive *every* supported
prefix, including intermediate steps of both indirect store instructions. -/
theorem TailRun.prefix_frame (h : TailRun P pc F g xs s t) (hf : 257 ≤ F)
    {j : ℕ} (hj : j ≤ steps xs.length) {u : State} (hu : u ∈ (run P j s).support) :
    Frame F s.mem u.mem ∧ u.mem 220 = s.mem 220 ∧ u.mem 222 = s.mem 222 := by
  have same := h.prefixWrites.frame j hj u hu
  have keep (a : ℕ) (lo : a < F) (counter : a ≠ 221) (bank : a < 223 ∨ 229 < a) :
      u.mem a = s.mem a := by
    apply same
    intro hit
    have := writes_below lo hit
    omega
  exact ⟨fun a lo own => keep a lo (by omega) (by omega),
    keep 220 (by omega) (by decide) (by decide), keep 222 (by omega) (by decide) (by decide)⟩

theorem TailRun.peak (h : TailRun P pc F g xs s t) (well : WellFormed s) :
    t.peak ≤ s.peak + 2 * bill F pc g xs := by
  have member : t ∈ (run P (steps xs.length) s).support := by
    rw [h.run_eq, PMF.mem_support_pure_iff]
  have he := peak_le_initial_plus_twice_elapsed P _ s t well member
  rwa [h.time, Nat.add_sub_cancel_left] at he

/-- The simulated guest has halted but the host is live at the return boundary. -/
theorem run_boundary (inv : Inv G base F z s) (halt : z.guest.halted = true)
    (place : Placed P (boundary base G.length) (code (boundary base G.length))) :
    ∃ t, TailRun P (boundary base G.length) F z.guest.mem z.journal s t := by
  have start := inv.pc
  rw [Mark.pc, ite_eq_left halt] at start
  exact run_tail inv.high inv.live start place inv.regs inv.image

/-- The tail can follow the actual compiled program with any caller on both sides. -/
theorem placed_after_guest (before G after : Program) :
    let pc := boundary before.length G.length
    Placed (before ++ Compile.program before.length G ++ code pc ++ after) pc (code pc) := by
  have size : (before ++ Compile.program before.length G).length = boundary before.length G.length := by
    rw [List.length_append, Compile.program_size]
    rfl
  have h := placed_code (before ++ Compile.program before.length G) after
  rw [size] at h
  exact h

#print axioms bill_linear
#print axioms run_tail
#print axioms run_boundary
#print axioms TailRun.answer_during
#print axioms TailRun.prefix_frame
#print axioms TailRun.peak

end CVPRelease.Verdict
