import ExactCVP.ReleaseCorrSpaceCopy

/-! # Pricing and copying the original signed words -/

namespace CVPRelease.CorrSpace

open LinftySVP.Algorithm (Memory bits)
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib.Compose (data_word)
open Spec (Basis Coeff)
open ScoreRAM (clearedX clearedV)
open Edge (ExactRun RowAt Observed)
open CorrInit (rowWrites transferLog replaceTicks)
open CVP.ResidentPack (numeratorWidth coeffWidth matrix_bits target_bits coeff_bits)
open CVPBase.Distance (denominator clear_size)

variable {m n r : ℕ} {p : Plan} {u : Memory}
  {B : Basis m n} {t : Fin m → ℚ} {us roots : List (Coeff n)}

/-- Roots are not read during relocation. A width bound on them is unnecessary. -/
def payload (B : Basis m n) (t : Fin m → ℚ) (us : List (Coeff n)) : ℕ :=
  numeratorWidth B t + (denominator B t).size + coeffWidth 0 us

def window (p : Plan) (B : Basis m n) (t : Fin m → ℚ) (us : List (Coeff n)) (R : ℕ) : Window :=
  p.window m n us.length R (payload B t us)

def flatX (B : Basis m n) (t : Fin m → ℚ) (k : Fin (m*n)) : ℤ :=
  clearedX B t k.divNat k.modNat

def flatMoves (us : List (Coeff n)) (k : Fin (us.length*n)) : ℤ :=
  us.get k.divNat k.modNat

theorem rows_flat :
    CorrBatch.Rows u r us ↔ RowAt u r (flatMoves us) := by
  have eq : CorrBatch.Rows u r us ↔ Edge.TableAt u r us.get := by
    constructor
    · exact fun h i => h i.val _ (List.getElem?_eq_getElem i.isLt)
    · intro h i x hi
      obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
      exact h ⟨i, lt⟩
  exact eq.trans Edge.tableAt_iff_flat

theorem payload_le (p : Plan) (B : Basis m n) (t : Fin m → ℚ) (us : List (Coeff n)) (R : ℕ) :
    payload B t us ≤ (window p B t us R).width :=
  (Nat.le_add_right _ p.cap.size).trans (Nat.le_add_right ..)

theorem fitsX (p : Plan) (B : Basis m n) (t : Fin m → ℚ) (us : List (Coeff n))
    (R : ℕ) (k : Fin (m*n)) :
    bits (flatX B t k) ≤ ((window p B t us R).env 0).width := by
  refine data_word (le_trans ?_ (payload_le ..))
  exact ((clear_size ..).trans (Nat.add_le_add_right (matrix_bits B t k.divNat k.modNat) _)).trans
    (Nat.le_add_right ..)

theorem fitsV (p : Plan) (B : Basis m n) (t : Fin m → ℚ) (us : List (Coeff n))
    (R : ℕ) (i : Fin m) :
    bits (clearedV B t i) ≤ ((window p B t us R).env 0).width := by
  refine data_word (le_trans ?_ (payload_le ..))
  exact ((clear_size ..).trans (Nat.add_le_add_right (target_bits B t i) _)).trans
    (Nat.le_add_right ..)

theorem fitsMoves (p : Plan) (B : Basis m n) (t : Fin m → ℚ) (us : List (Coeff n))
    (R : ℕ) (k : Fin (us.length*n)) :
    bits (flatMoves us k) ≤ ((window p B t us R).env 0).width := by
  refine data_word (le_trans ?_ (payload_le ..))
  exact (coeff_bits 0 us _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.get_mem us k.divNat))) k.modNat).trans (Nat.le_add_left ..)

namespace Entry

variable (h : Entry p B t us roots u) (a : Prepared p m n us.length roots.length u)
include h a

theorem matrix_exact :
    let dst := p.x n us.length roots.length
    (∃ v, ExactRun (window p B t us roots.length) matrixText u v (replaceTicks (m*n))
      (rowWrites dst (m*n)) ∧ RowAt v dst (flatX B t)) ∧
    Observed matrixText u (transferLog true p.matrix dst (flatX B t)) := by
  intro dst
  have ⟨_, _, _, hm, hn, _⟩ := h.bounds.limits (payload B t us)
  exact copy_exact ⟨120, by decide⟩ ⟨121, by decide⟩ ⟨103, by decide⟩ ⟨122, by decide⟩
    (by decide) (by decide) (by decide) (h.bounds.matrixRegion _) hm hn rfl
    h.args.rows h.args.cols a.ports.matrix h.args.matrix
    (Edge.tableAt_iff_flat.mp h.matrix) (fitsX p B t us roots.length)

theorem target_exact :
    let dst := p.y m n us.length roots.length
    (∃ v, ExactRun (window p B t us roots.length) targetText u v (replaceTicks m)
      (rowWrites dst m) ∧ RowAt v dst (clearedV B t)) ∧
    Observed targetText u (transferLog true p.target dst (clearedV B t)) := by
  intro dst
  have ⟨hi, _, _, hm, _, _⟩ := h.bounds.limits (payload B t us)
  exact copy_exact ⟨120, by decide⟩ ⟨8, by decide⟩ ⟨104, by decide⟩ ⟨123, by decide⟩
    (by decide) (by decide) (by decide) (h.bounds.targetRegion _) hm
    (le_trans (by decide : 1 ≤ 256) hi.le) (Nat.mul_one _) h.args.rows rfl
    a.ports.target h.args.target h.target (fitsV p B t us roots.length)

theorem moves_exact :
    let dst := p.table m n us.length roots.length
    (∃ v, ExactRun (window p B t us roots.length) movesText u v (replaceTicks (us.length*n))
      (rowWrites dst (us.length*n)) ∧ RowAt v dst (flatMoves us)) ∧
    Observed movesText u (transferLog true p.moves dst (flatMoves us)) := by
  intro dst
  have ⟨_, _, _, _, hn, hk⟩ := h.bounds.limits (payload B t us)
  exact copy_exact ⟨125, by decide⟩ ⟨121, by decide⟩ ⟨105, by decide⟩ ⟨124, by decide⟩
    (by decide) (by decide) (by decide) (h.bounds.movesRegion _) hk hn rfl
    h.args.number h.args.cols a.ports.moves h.args.moves (rows_flat.mp h.moves) (fitsMoves p B t us roots.length)

theorem result (mat : RowAt u (p.x n us.length roots.length) (flatX B t))
    (tar : RowAt u (p.y m n us.length roots.length) (clearedV B t))
    (mov : RowAt u (p.table m n us.length roots.length) (flatMoves us)) :
    Result p B t us roots u :=
  ⟨⟨a.ports, h.bounds.space, (Edge.tableAt_iff_flat (X := clearedX B t)).mpr mat,
    tar, rows_flat.mpr mov⟩, a.extra, h.bounds.buffers, h.rows, h⟩

end Entry

#print axioms Entry.matrix_exact
#print axioms Entry.target_exact
#print axioms Entry.moves_exact
#print axioms Entry.result

end CVPRelease.CorrSpace
