import ExactCVP.ReleaseOrientForkPrepare

/-! # End-to-end deterministic path through the true arm

The density bound is used only after the comparison. The same Text, with
an arbitrary and potentially randomized false arm, has an exact deterministic
return on every sparse input.
-/

namespace CVPRelease.OrientFork

open LinftySVP.Algorithm (Memory Program State run bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment SameOutside Op testState testState_pc transfer
  transfer_pc transfer_mem)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)
open Spec (Basis Coeff)
open Edge (Fits RowAt TableAt ExactRun rowView)

variable {m n : ℕ}

open LinftySVP.Algorithm.Structured.Named.Op (lower)
variable {r : Request m n} {s y : Memory} {W : Window} {k : ℕ}

variable {body : Text}

theorem bit_fits (w : Fin n → Bool) (k : ℕ) : Fits (k+1) (ActualTags.bitLift w) := by
  intro i
  have one : bits (ActualTags.bitLift w i) ≤ 1 := by
    rcases ActualTags.bitLift_binary w i with b | b <;> rw [b] <;> decide
  exact one.trans (Nat.le_add_left ..)

theorem Width.bounds (a : Width r k) :
    SparsePairs.Bounds (k+1) (r.width k) (ScoreRAM.clearedX r.B r.t)
      (ScoreRAM.clearedV r.B r.t) r.xs.get r.ys.get (ActualTags.bitLift r.w) :=
  SparsePairs.list_bounds r.B r.t
    (fun x hx i => (a.left x hx i).trans (Nat.le_succ k))
    (fun y hy i => (a.right y hy i).trans (Nat.le_succ k)) (bit_fits r.w k)

theorem Pointers.search (h : Pointers r s) (l : Layout r)
    (fr : SameOutside (SparsePairs.searchWrites r.bases r.count n) s y) : Pointers r y := by
  have hi := l.high
  have stay (i : ℕ) (lo : 217 ≤ i) (up : i ≤ 225) (ne : i ≠ 220) : y i = s i := by
    apply fr
    rw [SparsePairs.mem_searchWrites]
    simp only [SparsePairs.outputs, Request.bases, Finset.mem_union, mem_rg]
    omega
  exact ⟨(stay 217 (by decide) (by decide) (by decide)).trans h.answer,
    (stay 225 (by decide) (by decide) (by decide)).trans h.tail⟩

/-- Keep the chronological occurrence, every sum, every original key and
the empty-result registers in addition to the public pointer. -/
structure Searched (r : Request m n) (s : Memory) : Prop where
  small : r.Small
  raw : Raw r s
  ptrs : Pointers r s
  result : SparsePairs.Result r.bases r.B r.t r.xs r.ys (ActualTags.bitLift r.w) s

theorem Searched.read_eq (h : Searched r s) : read n s = r.choice := by
  rw [read, h.ptrs.answer, Int.toNat_natCast]
  exact funext h.result.answer

theorem Searched.resident (h : Searched r s) (clean : Guest.Clean r.stop s) :
    Resident r.F r.choice s := by
  have := h.raw.layout.high
  refine ⟨r.bases.answer, r.stop, h.ptrs.answer, h.ptrs.tail, ?_, ?_, le_rfl,
    h.result.answer, clean⟩
  · simp only [Request.bases]; omega
  · unfold Request.stop; omega

theorem Searched.program_eq (h : Searched r s) {M : Type → Type} [Monad M]
    (coins : ∀ l, M (Fin l → Bool)) (draw : DenseCoeff.Interpreter n M) :
    Orient.program r.c r.B r.t r.w r.xs r.ys coins draw = pure (read n s) := by
  rw [h.read_eq]
  exact Orient.program_sparse r.B r.t r.c r.w coins draw (r.scaled.mp h.small)

def Request.sparseTicks (r : Request m n) :=
  r.frontTicks + (1 + (17 + SparsePairs.searchTicks r.count m n))

theorem sparse_exact (a : Raw r s) (fit : Width r k) (small : r.Small) :
    ∃ y, ExactRun (r.window k) sparse s y (17 + SparsePairs.searchTicks r.count m n)
      (writes r) ∧ Searched r y := by
  have room := a.layout.room k
  have last : r.stop ≤ (r.window k).hi := r.room small
  obtain ⟨b, setup, input, ptrs⟩ := prepare_exact a room last
  obtain ⟨y, path, res⟩ := SparsePairs.search_exact (a.layout.search last) input fit.bounds
    (r.score_room k)
  have full := (setup.enlarge (show low ⊆ writes r from Finset.subset_union_left)).seq
    (path.enlarge (search_sub r))
  exact ⟨y, full, small, a.keep (keep_writes a.layout full.frame),
    ptrs.search a.layout path.frame, SparsePairs.result_of_integer res⟩

/-- A single placement-independent exact trace. The sign used in the
conditional is the computed one. No premise about the dense text occurs. -/
theorem program_exact (body : Text) (a : Raw r s) (fit : Width r k) (small : r.Small) :
    ∃ y, ExactRun (r.window k) (program body) s y r.sparseTicks (writes r) ∧ Searched r y := by
  have room := a.layout.room k
  obtain ⟨x, test, d⟩ := front_exact a room
  have on := d.on.mpr small
  obtain ⟨y, search, res⟩ := sparse_exact d.raw fit (d.on.mp on)
  have arm := Build.Trace.ifPos (r := r[210]) (b := denseArm body) on room.test.bank
    (d.word _) (show Build.Trace (r.window k) (writes r) sparse x y
      (17 + SparsePairs.searchTicks r.count m n) from ⟨search.steps, search.frame, search.writes⟩)
  exact ⟨y, (test.enlarge (show low ⊆ writes r from Finset.subset_union_left)).seq
    ⟨arm.steps, arm.frame, arm.writes⟩, res⟩

/-- Works even if every word at and above F is dirty. A clean tail
beyond the returned pointer is transported whenever it was available. -/
theorem sparse_runs (body : Text) (a : Raw r s) (fit : Width r k) (small : r.Small) :
    Runs (r.window k) (program body) s r.sparseTicks (writes r) (fun y =>
      Searched r y ∧ SameOutside (writes r) s y ∧ Keep r.F s y ∧
      (∀ i ≥ r.stop, y i = s i) ∧
      (Guest.Clean r.stop s → Resident r.F r.choice y)) ∧
    PrefixIn (program body) s r.sparseTicks (writes r) := by
  obtain ⟨y, path, out⟩ := program_exact body a fit small
  have tail := after_stop a.layout path.frame
  exact ⟨path.runs ⟨out, path.frame, keep_writes a.layout path.frame, tail,
    fun clean => out.resident (fun i hi => (tail i hi).trans (clean i hi))⟩, path.writes⟩

theorem empty_ticks (empty : r.u = 0 ∨ r.v = 0) :
    r.Small ∧ r.sparseTicks = 5*(n - hot r.c n) + 8*n + 63 ∧ r.stop = r.F+n ∧ r.choice = 0 := by
  have zero : r.count = 0 := Nat.mul_eq_zero.mpr empty
  have small : r.Small := by rw [Request.Small, zero]; exact Nat.zero_le _
  have nil := List.length_eq_zero_iff.mp
    ((Orient.length_pairSums (ActualTags.bitLift r.w) r.xs r.ys).trans zero)
  refine ⟨small, ?_, by simp [Request.stop, zero], ?_⟩
  · rw [Request.sparseTicks, zero, SparsePairs.no_pair_ticks, Request.frontTicks,
      OrientTest.exactTicks, ite_eq_left (show r.u * r.v ≤ OrientTest.threshold r.c n from small), OrientTest.exponent]
    omega
  · rw [Request.choice, nil, CleanList.choose_nil]

#print axioms sparse_exact
#print axioms program_exact
#print axioms sparse_runs
#print axioms Searched.program_eq
#print axioms empty_ticks

end CVPRelease.OrientFork

