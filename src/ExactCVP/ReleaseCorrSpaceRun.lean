import ExactCVP.ReleaseCorrSpaceData

/-! # One path through setup and all three transfers -/

namespace CVPRelease.CorrSpace

open LinftySVP.Algorithm (Memory Program State run)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Edge (ExactRun Observed Log)
open CorrInit (transferLog transferLog_length Placed)

variable {m n K R : ℕ} {p : Plan} {u : Memory} {P : Program} {s z v : State}
  {B : Basis m n} {t : Fin m → ℚ} {us roots : List (Coeff n)}

/-- Every tick is accounted for, including the final failed test and
exit transfer of each copy. No indirect access is hidden in setup. -/
def accessLog (p : Plan) (B : Basis m n) (t : Fin m → ℚ) (us : List (Coeff n)) (R : ℕ) : Log :=
  List.replicate 24 none ++
    (transferLog true p.matrix (p.x n us.length R) (flatX B t) ++
      (transferLog true p.target (p.y m n us.length R) (ScoreRAM.clearedV B t) ++
        transferLog true p.moves (p.table m n us.length R) (flatMoves us)))

theorem accessLog_length (p : Plan) (B : Basis m n) (t : Fin m → ℚ)
    (us : List (Coeff n)) (R : ℕ) :
    (accessLog p B t us R).length = ticks m n us.length := by
  simp only [accessLog, List.length_append, List.length_replicate, transferLog_length, ticks]

theorem space_exact (h : Entry p B t us roots u) :
    (∃ z, ExactRun (window p B t us roots.length) spaceText u z (ticks m n us.length)
      (writes p m n us.length roots.length) ∧ Result p B t us roots z) ∧
    Observed spaceText u (accessLog p B t us roots.length) := by
  let E := writes p m n us.length roots.length
  have b := h.bounds
  have ord := p.order m n us.length roots.length
  have := b.high
  have sx : setupWrites ⊆ E := Finset.subset_union_left
  have mx : CorrInit.rowWrites (p.x n us.length roots.length) (m*n) ⊆ E :=
    Finset.subset_union_left.trans Finset.subset_union_right
  have tx : CorrInit.rowWrites (p.y m n us.length roots.length) m ⊆ E :=
    Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right)
  have ux : CorrInit.rowWrites (p.table m n us.length roots.length) (us.length*n) ⊆ E :=
    Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)
  obtain ⟨⟨a, setup, reg⟩, o₀⟩ := setup_exact (w := payload B t us) b h.args
  have ha := h.keep (b.protected (setup.frame.mono sx))
  obtain ⟨⟨c, mat, xc⟩, o₁⟩ := ha.matrix_exact reg
  have hc := ha.keep (b.protected (mat.frame.mono mx))
  have reg' := reg.afterCopy (by omega) mat.frame
  obtain ⟨⟨d, tar, yd⟩, o₂⟩ := hc.target_exact reg'
  have hd := hc.keep (b.protected (tar.frame.mono tx))
  have reg'' := reg'.afterCopy (by omega) tar.frame
  have xd := row_before xc (by omega) (by omega) tar.frame
  obtain ⟨⟨z, mov, uz⟩, o₃⟩ := hd.moves_exact reg''
  have hz := hd.keep (b.protected (mov.frame.mono ux))
  have ports := reg''.afterCopy (by omega) mov.frame
  have xz := row_before xd (by omega) (by omega) mov.frame
  have yz := row_before yd (by omega) (by omega) mov.frame
  exact ⟨⟨z, (setup.enlarge sx).seq ((mat.enlarge mx).seq
    ((tar.enlarge tx).seq (mov.enlarge ux))), hz.result ports xz yz uz⟩,
    o₀.seq setup rfl (o₁.seq mat (transferLog_length ..) (o₂.seq tar (transferLog_length ..) o₃))⟩

/-- Composition interface with the sharp write set. -/
theorem space_run (h : Entry p B t us roots u) :
    Runs (window p B t us roots.length) spaceText u (ticks m n us.length)
      (writes p m n us.length roots.length) (Result p B t us roots) := by
  obtain ⟨_, path, ok⟩ := (space_exact h).1
  exact path.runs ok

abbrev Execution (p : Plan) (B : Basis m n) (t : Fin m → ℚ) (us roots : List (Coeff n)) :=
  Placed (window p B t us roots.length) spaceText (ticks m n us.length)
    (writes p m n us.length roots.length) (accessLog p B t us roots.length)
    (Result p B t us roots)

/-- Choose the final memory before the placement, then the return
state before the enclosing host. -/
theorem space_addressable (h : Entry p B t us roots u) :
    ∃ out, Correction.Uniform spaceProgram u (fun Q y j z =>
      j = ticks m n us.length ∧ Execution p B t us roots Q y z) (ticks m n us.length) out := by
  obtain ⟨⟨out, path, ok⟩, obs⟩ := space_exact h
  have all := CorrInit.place_exact (post := Result p B t us roots) path ok obs
    (accessLog_length ..) (by rw [ticks_eq]; omega) (fun _ => ⟨0, rfl⟩)
  refine ⟨out, fun y eq live => ?_⟩
  obtain ⟨z, data, hosts⟩ := all y eq live
  exact ⟨z, data, fun Q place => ⟨rfl, hosts Q place⟩⟩

theorem space_placed (h : Entry p B t us roots s.mem) (live : s.halted = false)
    (place : At P s.pc (spaceProgram s.pc)) :
    ∃ z, Execution p B t us roots P s z := by
  obtain ⟨_, all⟩ := space_addressable h
  obtain ⟨z, _, hosts⟩ := all s rfl live
  exact ⟨z, (hosts P place).2⟩

/-- Cleanliness is optional and is needed only beyond the new frontier. -/
def CleanFrom (u : Memory) (a : ℕ) : Prop := ∀ i, a ≤ i → u i = 0

theorem Protected.cleanFrom {v : Memory} (h : Protected p m n K R u v)
    {a : ℕ} (le : a ≤ p.stop m n K R) (tail : CleanFrom u a) :
    CleanFrom v (p.stop m n K R) :=
  fun i hi => (h.tail i hi).trans (tail i (le.trans hi))

theorem prefix_protected (e : Execution p B t us roots P s z)
    {j : ℕ} (le : j ≤ ticks m n us.length) (hv : v ∈ (run P j s).support) :
    Protected p m n us.length roots.length s.mem v.mem :=
  e.output.original.bounds.protected (e.writes.frame j le v hv)

theorem clean_tail (e : Execution p B t us roots P s z) (h : CleanFrom s.mem p.free) :
    CleanFrom z.mem (p.stop m n us.length roots.length) := by
  have := p.order m n us.length roots.length
  exact (e.output.original.bounds.protected e.frame).cleanFrom (by omega) h

#print axioms space_exact
#print axioms space_run
#print axioms space_addressable
#print axioms space_placed
#print axioms prefix_protected
#print axioms clean_tail

end CVPRelease.CorrSpace
