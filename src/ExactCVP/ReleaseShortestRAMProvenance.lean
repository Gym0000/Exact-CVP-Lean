import ExactCVP.ReleaseShortestRAMContract

/-! Scale-independent interpretation of the selected physical index. -/

namespace CVPRelease.ShortestRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)
open ScoreRAM

open Spec (Basis Coeff)
open SVPBoost (Tape Reply)

variable {m n p q a out w : ℕ} {e : ℚ} {Q : Basis m n} {X : IntTable m n}
  {pos : 0 < n} {xs : Tape n} {y : LinftySVP.Algorithm.Memory}

/-- Exact occurrence on the unmodified logical tape. A winning unit is a
column occurrence, even if a later reply supplies the same unit. -/
structure OriginalID (Q : Basis m n) (pos : 0 < n) (xs : Tape n) (i : Fin (n+xs.length)) :
    Prop where
  atID : (SVPBoost.columns n ++ xs)[i.val]? = some (some (SVPBoost.select Q pos Greedy.tie xs))
  minimal : ∀ j : Fin (n+xs.length), rows xs j ≠ 0 →
    SVPBoost.score Q (rows xs i) ≤ SVPBoost.score Q (rows xs j)
  first : ∀ j : Fin (n+xs.length), rows xs j ≠ 0 →
    SVPBoost.score Q (rows xs i) = SVPBoost.score Q (rows xs j) → i.val ≤ j.val

theorem OriginalID.entry {i : Fin (n+xs.length)} (h : OriginalID Q pos xs i) :
    entries xs i = some (SVPBoost.select Q pos Greedy.tie xs) := by
  have eq := h.atID
  rw [← entries_list] at eq
  simpa using eq

theorem OriginalID.row {i : Fin (n+xs.length)} (h : OriginalID Q pos xs i) :
    rows xs i = SVPBoost.select Q pos Greedy.tie xs := by rw [rows,h.entry]; rfl

theorem OriginalID.unique {i j : Fin (n+xs.length)}
    (left : OriginalID Q pos xs i) (right : OriginalID Q pos xs j) : i = j := by
  have nz := (SVPBoost.select_spec Q pos Greedy.tie xs).ne
  have eq := left.row.trans right.row.symm
  apply Fin.ext
  exact Nat.le_antisymm (left.first j (right.row.symm ▸ nz) (congrArg _ eq))
    (right.first i (left.row.symm ▸ nz) (congrArg _ eq.symm))

theorem chosen_original (clear : Cleared Q X e) (full : LinearIndependent ℚ Q.col)
    (pos : 0 < n) (xs : Tape n) : OriginalID Q pos xs (chosen X pos xs) := by
  have best := chosen_first clear full pos xs
  have win := chosen_eq clear full pos xs
  have nz := (SVPBoost.select_spec Q pos Greedy.tie xs).ne
  have less (i j : Fin (n+xs.length)) :
      scores X 0 (rows xs) i < scores X 0 (rows xs) j ↔
        SVPBoost.score Q (rows xs i) < SVPBoost.score Q (rows xs j) := by
    rw [SVPBoost.score_eq, SVPBoost.score_eq]
    exact clear.lt _ _
  constructor
  · rw [← entries_list]
    have eq : entries xs (chosen X pos xs) = some (SVPBoost.select Q pos Greedy.tie xs) := by
      unfold rows at win
      cases h : entries xs (chosen X pos xs) with
      | none =>
        rw [h] at win
        exact (nz win.symm).elim
      | some z =>
        rw [h] at win
        exact congrArg some win
    simpa using eq
  · intro j nonzero
    rw [← not_lt, ← less]
    exact (best.minimal j j.isLt ((clear.positive full _).mpr nonzero)).not_gt
  · intro j nonzero eq
    apply best.first j j.isLt
    apply le_antisymm (best.minimal j j.isLt ((clear.positive full _).mpr nonzero))
    rw [← not_lt, less, eq]
    exact lt_irrefl _

theorem scale_independent {Y : IntTable m n} {d : ℚ}
    (hx : Cleared Q X e) (hy : Cleared Q Y d) (full : LinearIndependent ℚ Q.col)
    (pos : 0 < n) (xs : Tape n) : chosen X pos xs = chosen Y pos xs :=
  (chosen_original hx full pos xs).unique (chosen_original hy full pos xs)

/-- This also covers a tape of zero length. -/
theorem fallback_id (clear : Cleared Q X e) (full : LinearIndependent ℚ Q.col)
    (pos : 0 < n) (bad : ∀ z, some z ∈ xs → z = 0) :
    ∃ j : Fin n, chosen X pos xs = Fin.castAdd xs.length j ∧
      SVPBoost.fallback Q pos Greedy.tie = SVPBoost.unit j := by
  have h := chosen_original clear full pos xs
  have fallback := h.row.trans (SVPBoost.no_candidates Q pos Greedy.tie xs bad)
  generalize chosen X pos xs = i at h fallback ⊢
  cases i using Fin.addCases with
  | left j =>
    rw [rows_unit] at fallback
    exact ⟨j,rfl,fallback.symm⟩
  | right j =>
    have eq := h.entry
    rw [entries,Fin.append_right] at eq
    have mem := List.get_mem xs j
    rw [eq] at mem
    exact ((SVPBoost.select_spec Q pos Greedy.tie xs).ne (bad _ mem)).elim

theorem Result.provenance (res : Result p q a out w Q X e pos xs y)
    (clear : Cleared Q X e) (full : LinearIndependent ℚ Q.col) :
    ∃! i : Fin (n+xs.length), OriginalID Q pos xs i ∧
      y 33 = (i.val : ℤ) ∧ y 53 = ((a+i.val*n : ℕ) : ℤ) := by
  have orig := chosen_original clear full pos xs
  exact ⟨_,⟨orig,res.index,res.ptr⟩,fun _ hi => hi.1.unique orig⟩

#print axioms chosen_original
#print axioms scale_independent
#print axioms fallback_id
#print axioms Result.provenance

end CVPRelease.ShortestRAM
