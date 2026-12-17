import ExactCVP.ReleaseCorrBatchVisit

/-! # Loop-head invariant and protected output prefixes -/

namespace CVPRelease.CorrBatch

open LinftySVP.Algorithm (Program State Memory run bits)
open LinftySVP.Algorithm.Structured (testState)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open Spec (Coeff)

variable {m n p q a k len : ℕ} {d : Params m n} {P : Program} {s z : State}
    {x : Coeff n} {xs : List (Coeff n)} {u : Memory}

/-- Separating the high output interval from the batch scratch and the
resident footprint also protects the dead part of the output capacity. -/
theorem gap_free (r : d.resident u) {i : ℕ} (lo : 30 ≤ i) (hi : i < d.base)
    (bank : i < 103 ∨ 113 ≤ i) (ctrl : i ≠ 256)
    (miss : i < q ∨ q+len ≤ i) : i ∉ d.footprint q len := by
  obtain ⟨_, ready⟩ := r.ready
  have free : i ∉ d.arena := CorrFrame.gap_outside ready lo hi
  rw [Params.mem_footprint]
  exact fun h => h.elim (fun h => h.elim free (by omega)) (by omega)

theorem high_free (r : d.resident u) {i : ℕ} (hi : d.cp+n ≤ i)
    (endOut : q+len ≤ d.base) : i ∉ d.footprint q len := by
  have lowerBound := r.lower
  have low := r.high
  obtain ⟨_, ready⟩ := r.ready
  have free : i ∉ d.arena := fun h =>
    Nat.not_lt_of_le hi (Finset.mem_range.mp (CorrFrame.footprint_subset ready r.spill h))
  rw [Params.mem_footprint]
  exact fun h => h.elim (fun h => h.elim free (by omega)) (by omega)

/-- At the loop head p and q point to the first unread and first unused
row. The available suffix of each buffer holds at least xs.length rows. -/
structure Pending (d : Params m n) (p q a : ℕ) (xs : List (Coeff n)) (u : Memory) : Prop where
  resident : d.resident u
  cur : Cursors p xs.length q a u
  counts : a + xs.length ≤ d.N
  buffers : Buffers d.base p q xs.length n
  input : Rows u p xs
  width : ∀ x ∈ xs, ∀ i, bits (x i) ≤ d.v

namespace Pending

theorem room (h : Pending d p q a xs u) : 256 < d.window.hi := by
  have := h.resident.high
  have := h.resident.lower
  have := d.window_end
  omega

theorem step (h : Pending d p q a (x::xs) s.mem)
    (v : Visit d P p q a xs.length x s z k) :
    Pending d (p+n) (q+d.taken x*n) (a+d.taken x) xs z.mem := by
  have taken := d.at_most_one x
  have counts : a+(xs.length+1) ≤ d.N := h.counts
  have buf : Buffers d.base p q (xs.length+1) n := h.buffers
  refine ⟨⟨h.resident.high, h.resident.spill, v.capacity, _, v.ready⟩, v.after,
    by omega, buf.step taken, (rows_cons.mp h.input).2.keep ?_,
    fun y hy => h.width y (List.mem_cons_of_mem _ hy)⟩
  have bound := Nat.mul_le_mul_right n (taken.trans (show 1 ≤ xs.length+1 by omega))
  obtain ⟨_, _, he, _, sep⟩ := buf
  rw [Nat.succ_mul] at he sep bound
  intro i lo hi
  apply v.frame
  apply gap_free h.resident <;> omega

end Pending

/-- The entire remaining run, including every later call, preserves
an already filled interval ending at the current cursor. -/
def Protected (P : Program) (s : State) (k q : ℕ) : Prop :=
  ∀ j ≤ k, ∀ y ∈ (run P j s).support, ∀ i, 258 ≤ i → i < q → y.mem i = s.mem i

theorem protected_of_writes (h : Pending d p q a xs s.mem)
    (wr : WritePrefix P s k (d.footprint q len)) : Protected P s k q := by
  have := h.buffers.outputEnd
  intro j hj y hy i lo hi
  apply wr.frame _ hj y hy
  apply gap_free h.resident <;> omega

theorem Protected.rows (h : Protected P s k q) (law : run P k s = PMF.pure z)
    (lo : 258 ≤ p) (hi : p+xs.length*n ≤ q) (old : Rows s.mem p xs) : Rows z.mem p xs :=
  old.keep fun i _ _ => h k le_rfl z (by rw [law]; simp) i (by omega) (by omega)

/-- Actual positive tests and back edges linking the visits. Each tail
starts with the memory left by the preceding emission and protects the
prefix up to its new cursor at every clock. -/
inductive History (d : Params m n) (P : Program) :
    ℕ → ℕ → ℕ → List (Coeff n) → State → State → ℕ → Prop where
  | nil {p q a : ℕ} {s z : State} (zero : Cursors p 0 q a s.mem)
      (guard : s.pc = d.entry+5)
      (stop : z = testState 103 d.limit (testState 104 d.site s)) :
      History d P p q a [] s z 2
  | cons {p q a i j : ℕ} {x : Coeff n} {xs : List (Coeff n)} {s y z : State} (guard : s.pc = d.entry+5)
      (first : Visit d P p q a xs.length x (testState 104 d.site s) y i)
      (safe : Protected P (testState 103 (d.entry+5) y) j (q+d.taken x*n))
      (rest : History d P (p+n) (q+d.taken x*n) (a+d.taken x) xs
        (testState 103 (d.entry+5) y) z j) :
      History d P p q a (x::xs) s z (1+i+1+j)

/-- Exact dense output, including the final cursors, from an arbitrary
loop head. The footprint ends at the true number of accepted rows. -/
structure LoopRun (d : Params m n) (P : Program) (p q a : ℕ) (xs : List (Coeff n))
    (s z : State) (k : ℕ) : Prop extends
    Segment d P s z k (d.loopSteps xs.length) (d.loopTime xs.length)
      (d.footprint q ((d.survivors xs).length*n)) where
  pc : z.pc = d.limit
  ready : d.resident z.mem
  after : Cursors (p+xs.length*n) 0 (q+(d.survivors xs).length*n)
    (a+(d.survivors xs).length) z.mem
  output : Rows z.mem q (d.survivors xs)
  protectedRows : Protected P s k q
  visits : History d P p q a xs s z k

end CVPRelease.CorrBatch
#print axioms CVPRelease.CorrBatch.Pending.step
#print axioms CVPRelease.CorrBatch.protected_of_writes
