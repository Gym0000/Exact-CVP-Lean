import ExactCVP.ReleaseRectangleRate
import ExactCVP.ReleaseTwice
import ExactCVP.ReleaseRecoverRowsBounds
import ExactCVP.ReleaseRecoverRowsAccess
import ExactCVP.ReleaseRecoverRowsBoundary

/-!
# Paid recovery of original signed coefficients

* `Ready` describes the initial coefficient arrays. Words 258 through 264
  hold n, the base of X, the two ID bases, the other table base, the shift
  base and the destination. `Ready.lookup` gives the pointwise interpretation.
* `runs`, `placed` and `paid_decoder` expose the fixed returning `text`.
  `accesses` gives every indirect access in program order. The decoder uses
  only the original pad, even if search has advanced the frontier in 111.
* `handoff` runs the decoder directly after `Rectangle.Result`. The machine
  does not inspect the result tag. `Handoff.fallback` covers its empty case.
* `program` appends the decoder to the actual rectangular search. `execute`
  and `execute_pairs` prove the joint segment and its memory observations.
  `Start.paid` bounds both clocks by the scheduled bill plus a single pass.
* `closed` and `closed_pairs` give the corresponding native run laws after
  one additional halt. The solver clock is used only in the specification.
-/
namespace CVPRelease.RecoverRows

open Spec (Coeff)
open CVP.Checks.AVW.Vectors (TripleIndex)
open CVPRelease.Flow
open FullTile (Locations)
open LinftySVP.Algorithm (Program State run)

variable {a b c n q d w v B N K pad : ℕ} {R : Twice.Tables n a b c} {h : Coeff n}
  {p : TripleIndex a b c} {D : Arrays n a b q} {L : Bases} {l : Locations}
  {C : Twice.Cleared d n} {s : State} {H Z : Program} {T : ℕ → ℕ}
open CVP.Parameters (Schedule block)
variable {plan : Schedule}

/-- One deterministic call, packaged with its entire indirect trace,
logarithmic cost, word bound, and a frame for every prefix. -/
theorem paid_decoder (ready : Ready L pad w D R h s.mem)
    (sel : Incumbent.TripleAt p s.mem) (live : s.halted = false)
    (here : Guest.Placed H s.pc (code s.pc)) :
    let A := pad.size + q.size + c.size + s.pc.size + 7
    ∃ t, Return H L pad w D R h p s t ∧
      run H (24*n+39) s = PMF.pure t ∧ t.pc = s.pc+62 ∧ t.halted = false ∧
      t.time ≤ s.time + overhead w A n ∧
      Chunks.Follows H s (accessLog L D R h p) ∧
      (∀ i : Fin n, t.mem (L.dst + i.val) = R.decode h p i ∧
        LinftySVP.Algorithm.bits (t.mem (L.dst + i.val)) ≤ w+2) ∧
      (∀ j ≤ 24*n+39, ∀ u ∈ (run H j s).support,
        LinftySVP.Algorithm.Structured.SameOutside (writes L n) s.mem u.mem ∧
        u.mem 111 = s.mem 111 ∧ ∀ k ≥ pad, u.mem k = s.mem k) := by
  intro A
  obtain ⟨t,r⟩ := placed ready sel live here
  rw [← (linear n pad q c w s.pc).1]
  refine ⟨t,r,r.run_eq,r.physical.pc,r.physical.live,
    r.time.trans (Nat.add_le_add_left (decoder_paid pad q c w s.pc n).2 _),
    accesses ready sel H s rfl live here,
    fun i => ⟨r.result.stored i,r.result.width i⟩,?_⟩
  intro j hj u hu
  have fr := r.physical.frame j hj u hu
  have keep := preserve ready.layout fr
  exact ⟨fr,keep.1,keep.2.1⟩

/-- Every supported composite exit has a real search breakpoint and an
exact, paid continuation from the memory at that breakpoint. -/
theorem Complete.access {ν : PMF (Exit (Answer a b c n))}
    (e : Complete H Z T plan K l v B C L w D R h s ν)
    (init : Start l v B C L w D R h s) (here : Guest.Placed H s.pc (program s.pc Z))
    (y) (hy : y ∈ ν.support) :
    ∃ x : Exit (TripleIndex a b c), x.state ∈ (run H x.ticks s).support ∧
      Handoff H Z l (2^block n) v C L w D R h s x y.state ∧
      Chunks.Follows H x.state (accessLog L D R h x.value) ∧
      y.ticks = x.ticks + ticks n ∧ y.value = answer R h x.value := by
  obtain ⟨μ,search,ok⟩ := e.traced
  obtain ⟨x,hx,path,eq⟩ := ok y hy
  obtain ⟨ready,sel⟩ := of_result init.ready path.search
  have site : Guest.Placed H x.state.pc (code x.state.pc) := by
    rw [path.search.pc]
    unfold program at here
    exact Compile.placed_right here
  exact ⟨x,search.physical.physical x hx,path,
    accesses ready sel H x.state rfl path.search.live site,eq⟩

/-- If all replies failed, the same program dereferences the two independently selected
row-zero pairs and row zero from the other table. -/
theorem all_failed (ready : Ready L pad w D R h s.mem)
    (live : s.halted = false) (here : Guest.Placed H s.pc (code s.pc))
    (pos : 0 < N) (xs : List (Option (TripleIndex a b c)))
    (failed : ∀ x ∈ xs, x = none)
    (sel : Incumbent.TripleAt (((R.input C h).search pos).choose xs) s.mem) :
    ∃ t, Return H L pad w D R h (Incumbent.fallback (R.input C h)) s t ∧
      read L n t.mem = R.decode h (Incumbent.fallback (R.input C h)) := by
  rw [Split.Search.choose_abort _ failed] at sel
  obtain ⟨t,r⟩ := placed ready sel live here
  exact ⟨t,r,r.result.words⟩

#print axioms text
#print axioms code
#print axioms program
#print axioms closedProgram
#print axioms budget
#print axioms accessLog
#print axioms runs
#print axioms placed
#print axioms paid_decoder
#print axioms handoff
#print axioms all_failed
#print axioms Complete.access
#print axioms Start.paid
#print axioms execute
#print axioms execute_pairs
#print axioms closed
#print axioms closed_pairs

end CVPRelease.RecoverRows
