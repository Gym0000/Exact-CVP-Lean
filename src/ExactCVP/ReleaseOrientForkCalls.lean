import ExactCVP.ReleaseOrientForkBounds

/-! # The actual nested calls in the arbitrary host program

The placements below coincide with the states in the whole execution,
including their times and peak counters. Each subroutine can therefore
also be used with its own, narrower, prefix and operand bounds.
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

open CVPRelease.Flow (Exit Segment)
open FlagImage (Stage)
variable {r : Request m n} {k L pc : ℕ} {body : Text} {P Z : Program} {T : ℕ → ℕ}
  {s z y : State}

variable {cap : Caps} {ν : PMF (Exit (Replies n))} {μ : PMF (Exit (Coeff n))}

private theorem pure_unique {x : State} (eq : PMF.pure x = PMF.pure y) : x = y :=
  (PMF.mem_support_pure_iff ..).mp (by rw [← eq, PMF.mem_support_pure_iff])

/-- The live call at pc+6, the exact orientation return at pc+28, and
the jump reaching z. No assumption about which arm is taken is needed. -/
theorem Routed.orientation (h : Routed r body k L P s z) (a : Raw r s.mem)
    (live : s.halted = false) :
    ∃ x y, Paid (r.window k) L P s x 6 low ∧ x.pc = s.pc+6 ∧
      OrientTest.AtInput r.c n r.u r.v x.mem ∧ At P x.pc (OrientTest.codeAt x.pc) ∧
      OrientTest.Returned r.c n r.u r.v P x y (OrientTest.exactTicks r.c n r.u r.v) ∧
      OrientTest.Footprint P x y (OrientTest.exactTicks r.c n r.u r.v) ∧
      y.pc = s.pc+28 ∧ run P r.frontTicks s = PMF.pure y ∧
      P[y.pc]? = some (.jmpPos 210 (sparsePC body s.pc)) ∧
      run P 1 y = PMF.pure z ∧ z.mem = y.mem := by
  obtain ⟨_, prep, input⟩ := test_exact a (a.layout.room k)
  have le : s.pc + (lowered (block testOps)).size ≤ L := by
    have lim := h.limit
    change s.pc + 6 ≤ L
    unfold exitPC sparsePC foldPC densePC at lim
    omega
  obtain ⟨x, pre, px, i⟩ := pay (post := OrientTest.AtInput r.c n r.u r.v)
    prep input live h.placed.start.first le
  have here : At P x.pc (OrientTest.codeAt x.pc) := px.symm ▸ h.placed.start.second
  obtain ⟨y, ret, foot, test⟩ := OrientTest.exact_placed i pre.live here
  change x.pc = s.pc+6 at px
  have py : y.pc = s.pc+28 := by rw [ret.pc, px]
  have head : P[y.pc]? = some (.jmpPos 210 (sparsePC body s.pc)) := by
    rw [py]; exact h.placed.jump
  have frontPath : run P r.frontTicks s = PMF.pure y := by
    rw [Request.frontTicks, LinftySVP.Algorithm.run_add, pre.span.run, PMF.pure_bind, test]
  have jump := h.paid.span.run
  rw [LinftySVP.Algorithm.run_add, frontPath, PMF.pure_bind] at jump
  have eq := pure_unique ((test_run ret.live head).symm.trans jump)
  exact ⟨x, y, pre, px, i, here, ret, foot, py, frontPath, head, jump,
    by rw [← eq]; rfl⟩

/-- The low-level sparse ABI can be inspected just before execution.
All three scratch pointers are derived from r.F by the seventeen
instructions in prepare. This is the same y as the outer pure return. -/
theorem Routed.search (h : Routed r body k L P s z) (fit : Width r k)
    (ret : SparseReturn r body k L P s y) :
    z.pc = sparsePC body s.pc ∧ z.mem 210 = 1 ∧
    ∃ x, Paid (r.window k) L P z x 17 low ∧ x.pc = sparsePC body s.pc + 17 ∧
      run P (r.frontTicks+1+17) s = PMF.pure x ∧
      Pointers r x.mem ∧ SparsePairs.Resident r.bases r.B r.t r.xs r.ys
        (ActualTags.bitLift r.w) x.mem ∧
      At P x.pc (SparsePairs.searchProgram x.pc) ∧
      ScoreRAM.Returned r.ceiling L (r.width k) m n P x y 129
        (SparsePairs.searchTicks r.count m n) (SparsePairs.budget r.count m n)
        (SparsePairs.searchWrites r.bases r.count n) ∧
      PrefixIn SparsePairs.searchText x.mem (SparsePairs.searchTicks r.count m n)
        (SparsePairs.searchWrites r.bases r.count n) ∧
      SparsePairs.Preserved P x r.bases r.B r.t r.xs r.ys (ActualTags.bitLift r.w) := by
  have small := ret.result.small
  obtain ⟨pc, bit, there⟩ := h.sparse_entry small
  have raw := h.tested.raw
  have stop := r.room (h.tested.on.mp (by rw [bit]; decide))
  obtain ⟨_, setup, input, ptrs⟩ := prepare_exact raw (raw.layout.room k) stop
  have le : z.pc + (lowered prepare).size ≤ L := by
    have lim := h.limit
    rw [pc, prepare_size]
    unfold exitPC at lim
    omega
  obtain ⟨x, pre, px, ready, ptr⟩ :=
    pay (post := fun v => SparsePairs.Resident r.bases r.B r.t r.xs r.ys
      (ActualTags.bitLift r.w) v ∧ Pointers r v)
      setup ⟨input, ptrs⟩ h.paid.live there.first le
  have here : At P x.pc (SparsePairs.searchProgram x.pc) := px.symm ▸ there.second
  rw [pc, prepare_size] at px
  have endPC : x.pc+129 ≤ L := by rw [px]; exact h.limit
  have lay := raw.layout.search (W := SparsePairs.window r.ceiling r.B r.t (k+1) r.u r.v) stop
  have hx : ∀ v ∈ r.xs, Fits (k+1) v :=
    fun _ hv j => (fit.left _ hv j).trans (Nat.le_succ _)
  have hy : ∀ v ∈ r.ys, Fits (k+1) v :=
    fun _ hv j => (fit.right _ hv j).trans (Nat.le_succ _)
  obtain ⟨v, actual, _, saved, _⟩ := SparsePairs.list_placed (a := x) lay ready hx hy
    (bit_fits r.w k) pre.live here endPC
  have prefixPath : run P (r.frontTicks+1+17) s = PMF.pure x := by
    rw [LinftySVP.Algorithm.run_add, h.paid.span.run, PMF.pure_bind, pre.span.run]
  have same := ret.paid.span.run
  rw [Request.sparseTicks, ← Nat.add_assoc, ← Nat.add_assoc, LinftySVP.Algorithm.run_add,
    prefixPath, PMF.pure_bind] at same
  have eq : v = y := pure_unique (actual.run_eq.symm.trans same)
  subst v
  have prefixIn := (SparsePairs.list_contract lay ready hx hy (bit_fits r.w k)).2.1
  exact ⟨pc, bit, x, pre, px, prefixPath, ptr, ready, here, actual, prefixIn, saved⟩

#print axioms Routed.orientation
#print axioms Routed.search

end CVPRelease.OrientFork

