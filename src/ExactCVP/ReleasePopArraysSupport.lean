import ExactCVP.ReleasePopArraysWidths

/-! # From the supported child to the actual coefficient array -/
namespace CVPRelease.PopArrays

open LinftySVP.Algorithm (Program State)
open ListSpine (desc variance)
open RootReturn (Data)
open RiseLoop (Request)
open SpineLaw (Table Rows erase)
open SpineBudget (coefficients rowLimit)

variable {m n L b H g a i unit grow : ℕ} {D : Data m n} {P : Program} {v u : State}
    {xs : Table} {hi : i+1 < (desc D H g a).frames.length}

/-- Match the forward ordinal to the signed prefix on the reversed suffix. -/
theorem signed_interval (cert : Original D L)
    (sup : RisePrice.Supported (desc D H g a) D.d (i+1) hi xs) :
    ReaderPrice.SignedInterval D.A D.t L (desc D H g a).frames[i+1] xs := by
  have chronological : SpineBudget.Original D.A D.t (variance D) ((D.b : ℚ) / D.q)
      D.d D.a L (desc D H g a).frames.reverse := by
    unfold Original at cert
    rw [SpineBudget.backwards_eq] at cert
    exact cert
  exact ReaderPrice.signed_prefix chronological
    (i := i+1) ⟨List.getElem?_eq_getElem hi,sup.member⟩

/-- Signed bounds survive decoding at the exact row type, including stride zero. -/
theorem fits_rows {l w : ℕ} {ys : Rows l} (h : SpineBudget.Signed w (erase ys)) :
    Edge.FitsTable w ys.get := by
  have signed := h.read l
  rw [SpineLaw.read_erase] at signed
  exact fun r k => (signed _ (List.get_mem _ r)).size k

/-- The dependent reindexing preserves the row boundaries as well as the words. -/
theorem row_identity (sup : RisePrice.Supported (desc D H g a) D.d (i+1) hi xs)
    (u : State) :
    let j := popped D H g a i hi xs u
    erase j.xs = xs ∧ erase j.rows = xs ∧ j.rows.length = xs.length ∧
      ForestArgs.rowWords j.rows = xs.flatten := by
  intro j
  have decoded : erase j.xs = xs := sup.typed.roundtrip
  have reindexed : erase j.rows = xs := (SpineLaw.erase_reindex j.residual j.xs).trans decoded
  exact ⟨decoded,reindexed,j.rows_length.trans (List.length_map _),
    (SpineLaw.flatten_erase j.rows).symm.trans (congrArg List.flatten reindexed)⟩

/-- Rank-sensitive and uniform estimates on precisely the child read at this slot. -/
theorem children (cert : Original D L)
    (act : RisePrice.Active (desc D H g a) D.d b grow i hi xs u) :
    let j := popped D H g a i hi xs u
    Edge.FitsTable (j.cur.remaining * SpineBudget.increment n L) j.rows.get ∧
    Edge.FitsTable (coefficients n L) j.rows.get ∧
    j.rows.length.size ≤ 10*n+11 ∧ j.rows.length ≤ rowLimit n D.d := by
  intro j
  have signed := signed_interval cert act.supported
  obtain ⟨_,eq,len,_⟩ := row_identity act.supported u
  refine ⟨fits_rows ?_,fits_rows ?_,?_,len.trans_le act.supported.rows⟩
  · rw [eq]
    exact signed.signed
  · rw [eq]
    exact signed.uniform
  · rw [len]
    exact act.supported.count.trans (RisePrice.count_le ..)

/-- Decode the actual published arguments at any subsequent allocation cursor. -/
theorem emission (req : Request (desc D H g a) P v unit i hi xs u)
    (act : RisePrice.Active (desc D H g a) D.d b grow i hi xs u) (f : ℕ) :
    let j := popped D H g a i hi xs u
    SpineBudget.Emission n D.d j.parent j.cur
      (ForestArgs.emitArgs n j.cur.cols j.cur.result.index f) := by
  have h := act.args 0 0 f
  rw [req.parent.args] at h
  exact h

/-- The forest uses the recomputed cut, while the weights use the stored cut.
Both reindexings decode the very same table. -/
theorem reader {j : AuxEntry.Job m n} (ok : AuxEntry.Valid j)
    (s : ReaderPrice.SignedInterval j.A j.t L j.cur (erase j.xs)) :
    ReaderPrice.Priced L (ReaderPrice.auxJob j.A j.t j.cur (AuxSeal.next ok + 8))
      (AuxSeal.child ok) := by
  have eq : AuxSeal.child ok = ReaderPrice.auxRows j.A j.cur (erase j.xs) := by
    erw [AuxSeal.child_cast,ReaderPrice.auxRows,
      SpineLaw.read_reindex (SpineLaw.child_rank ok.ctx),SpineLaw.read_erase]
    rfl
  rw [eq]
  exact ReaderPrice.auxiliary_raw s _

#print axioms signed_interval
#print axioms fits_rows
#print axioms row_identity
#print axioms children
#print axioms emission
#print axioms reader

end CVPRelease.PopArrays
