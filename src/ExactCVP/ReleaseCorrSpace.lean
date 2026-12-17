import ExactCVP.ReleaseCorrInit
import ExactCVP.ReleaseCorrBatch
import ExactCVP.ReleaseScoreRAM
import ExactCVP.ReleaseCorrSpaceTrace
import ExactCVP.ReleaseCorrSpaceTests

/-!
# Forward allocation and relocation for a batch of corrections

The 66-instruction returning fragment reads registers 120–129. It computes
the end of the survivor buffer by multiplication, fills registers 100–111,
and runs three countdown copies. The only other cells it can write are
8–13, 256, the new matrix and target, and the new move prefix. Register 28,
the survivor slots, the workspace through the current point, and the gap
for the prepended row retain their previous contents.

* `Entry` and `entry_iff` specify the original instance and four independently
  addressed high arrays. Any compatible overlaps are allowed.
* `space_run` and `from_words` are compositional RAM contracts.
  `space_addressable` chooses the output memory before the host and PC.
* `allocate` gives the complete placed handoff. `space_placed` returns the
  same execution as a record with a continuation law.
* `prefix_uniform`, `read_iff` and `store_iff` locate the actual instructions
  and transfers. `elapsed` sums their real charges. `time_le` allows explicit
  rational and move bit bounds, while `wire_time` uses the original encoding.
* `exists_entry` and `dirty_run` witness arbitrary old sparse memory.
  The tests include both empty counts, each count zero independently, zero
  columns, a signed rational instance, and overlapping move and root rows.
-/

namespace CVPRelease.CorrSpace

open LinftySVP.Algorithm (Program State run space WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib (PrefixIn WordsAt)
open Spec (Basis Coeff)

variable {m n : ℕ} {p : Plan} {P : Program} {s : State}
    {B : Basis m n} {t : Fin m → ℚ} {us roots : List (Coeff n)}

/-- The new frontier is the end of the prefix of K stored moves. The
space between the target and that prefix is exactly one row, even for
K or n zero. All addresses agree with the initializer's own layout. -/
theorem layout (p : Plan) (m n K R : ℕ) :
    let q := p.config m n K R
    let cp := q.cp (K+1) n
    q.base = p.free + R*n ∧ q.cap = p.cap ∧
    cp = q.base + (K+1) + 10 + (K+1)*n ∧
    q.matrixBase = cp+n ∧ q.targetBase = q.matrixBase+m*n ∧
    q.up n = q.targetBase+m ∧ q.moveBase = q.targetBase+m+n ∧
    p.stop m n K R = q.moveBase+K*n :=
  ⟨rfl, rfl, rfl, rfl, rfl, p.up_eq m n K R, rfl, rfl⟩

/-- Return at the next instruction with the exact raw initialization
ports and the reserved batch buffers. No initialization or correction
is executed. The prefix statements quantify over the original host. -/
theorem allocate (h : Entry p B t us roots s.mem) (live : s.halted = false)
    (place : At P s.pc (spaceProgram s.pc)) :
    let K := us.length
    let R := roots.length
    let q := p.config m n K R
    let f' := p.stop m n K R
    let E := writes p m n K R
    let k := 45 + 8*(m*n + m + K*n)
    ∃ z : State, run P k s = PMF.pure z ∧ z.pc = s.pc+66 ∧ z.halted = false ∧
      WellFormed z ∧ CorrInit.Raw q B t us z.mem ∧ CorrInit.Ports q m n K z.mem ∧
      z.mem 108 = ↑p.roots ∧ z.mem 109 = ↑R ∧ z.mem 110 = ↑p.free ∧ z.mem 111 = ↑f' ∧
      CorrBatch.Buffers q.base p.roots p.free R n ∧ CorrBatch.Rows z.mem p.roots roots ∧
      Entry p B t us roots z.mem ∧ WordsAt z.mem 100 (outWords p m n K R) ∧
      WordsAt z.mem 120 (argWords p m n K R) ∧ Copies p m n K R s.mem z.mem ∧
      PrefixIn spaceText s.mem k E ∧ SameOutside E s.mem z.mem ∧ WritePrefix P s k E ∧
      Chunks.Follows P s (accessLog p B t us R) ∧
      PrefixBounds P s k f' ((window p B t us R).env (s.pc+66)).width ∧
      z.time ≤ s.time + wireBudget p B t us R s.pc ∧
      z.peak ≤ max s.peak (space s.mem) + 2*(z.time - s.time) ∧
      (CleanFrom s.mem p.free → CleanFrom z.mem f') ∧
      ∀ j ≤ k, ∀ v ∈ (run P j s).support,
        v.halted = false ∧ s.time ≤ v.time ∧ v.time ≤ s.time + wireBudget p B t us R s.pc ∧
        SameOutside E s.mem v.mem ∧ Protected p m n K R s.mem v.mem ∧
        v.mem 28 = s.mem 28 ∧ (CleanFrom s.mem f' → CleanFrom v.mem f') := by
  intro K R q f' E k
  obtain ⟨z, e⟩ := space_placed h live place
  have a := e.output
  have ex := a.extra
  have eq : k = ticks m n us.length := (ticks_eq ..).symm
  rw [eq]
  refine ⟨z, e.law, e.pc, e.live, e.well, a.raw, a.raw.ports, ex.input, ex.count, ex.output,
    ex.next, a.buffers, a.rows, a.original, a.words.1, a.words.2.1, copies h e,
    e.localWrites, e.frame, e.writes, e.logbook, e.span.prefix, wire_time e,
    e.peak, clean_tail e, ?_⟩
  intro j hj v hv
  have pr := prefix_protected e hj hv
  have fr := e.writes.frame j hj v hv
  have time := prefix_time e hj hv
  have := h.bounds.high
  have := p.order m n us.length roots.length
  exact ⟨(e.during hj hv).1, time.1, time.2, fr, pr,
    fr _ (by rw [mem_writes]; omega), pr.cleanFrom le_rfl⟩

#print axioms spaceText
#print axioms spaceProgram
#print axioms program_clean
#print axioms layout
#print axioms space_run
#print axioms from_words
#print axioms space_addressable
#print axioms space_placed
#print axioms allocate
#print axioms prefix_uniform
#print axioms read_iff
#print axioms store_iff
#print axioms elapsed
#print axioms time_le
#print axioms wire_time
#print axioms clean_tail
#print axioms zero_moves
#print axioms zero_roots
#print axioms empty_test
#print axioms no_moves_test
#print axioms no_roots_test
#print axioms zero_columns_test
#print axioms signed_overlap_test

end CVPRelease.CorrSpace
