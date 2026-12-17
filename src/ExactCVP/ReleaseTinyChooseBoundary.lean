import ExactCVP.ReleaseTinyChooseSchedule

/-!
# Empty dimensions, a single leaf, and constant scores

The empty row has a valid base and zero span. Even this case writes and
rereads one actual score, which can be nonzero for a nonempty target.
-/

namespace CVPRelease.TinyChoose

open LinftySVP.Algorithm.Structured
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Spec (Basis)
open Edge (RowAt)
open MixedRadix (best)
open Tiny (table)

variable {m n k p q a out : ℕ} {s : LinftySVP.Algorithm.Memory}
  {A : Basis m n} {t : Fin m → ℚ} {e : ℤ}
  {X : IntTable m n} {y : Fin m → ℤ} {Z : IntTable k n}

/-- The single-row physical interface does not require a special scan
or a second score word, regardless of the coefficient stride. -/
theorem singleton {V : IntTable 1 n} (l : Layout p q a out m n 1)
    (h : Handoff p q a out X y V s) :
    Runs (arena s p q a out m n 1) text s (m*(10*n+17)+35) (writes out 1) (fun b =>
      b 33 = 0 ∧ b 202 = (a : ℤ) ∧ b 204 = ((out+1 : ℕ) : ℤ) ∧
      b out = ScoreRAM.score X y (V 0) ∧ b 220 = b out ∧ RowAt b a (V 0)) := by
  obtain ⟨b, path, r⟩ := physical_exact (W := arena s p q a out m n 1)
    (by decide) l le_rfl h le_rfl (ScoreRAM.window_fits ..)
  rw [show m*(10*n+17)+35 = ticks m n 1 by rw [ticks_eq _ _ _ (by decide)]; omega]
  obtain ⟨i, _, id, val, ptr, row⟩ := r.winner
  rw [Subsingleton.elim i 0] at id val ptr row
  have cached : b out = ScoreRAM.scores X y V 0 := r.cache 0
  apply path.runs
  exact ⟨by simpa using id, by simpa using ptr, r.free, cached, val.trans cached.symm,
    by simpa using row⟩

/-- There is no entry condition on even a single coefficient or matrix
word here. The one score is the squared length of the signed target. -/
theorem zero_rank (A : Basis m 0) (t : Fin m → ℚ) (pos : 0 < e)
    (target : ∀ i, (y i : ℚ) = (e : ℚ) * t i)
    (l : Layout p q a out m 0 1) (ports : Ports p q a out m 0 1 s) (data : RowAt s q y) :
    Runs (arena s p q a out m 0 1) text s (m*17+35) (writes out 1) (fun b =>
      b 33 = 0 ∧ b 202 = (a : ℤ) ∧ b 204 = ((out+1 : ℕ) : ℤ) ∧
      b out = ∑ i, y i ^ 2 ∧ b 220 = b out ∧ RowAt b (b 202).toNat (best A t (table A)) ∧
      Preserved out 1 s b) ∧ PrefixIn text s (m*17+35) (writes out 1) := by
  have h : Handoff p q a out (0 : IntTable m 0) y (rows A t) s :=
    ⟨ports, fun _ j => Fin.elim0 j, data, fun _ j => Fin.elim0 j⟩
  have scale : Scaled A t 0 y e := ⟨pos, fun _ j => Fin.elim0 j, target⟩
  obtain ⟨b, path, r⟩ := exact_result (W := arena s p q a out m 0 1)
    scale (rows_ordered A t) l le_rfl h le_rfl (ScoreRAM.window_fits ..)
  have one : Tiny.leafCount 0 = 1 := rfl
  rw [show m*17+35 = ticks m 0 1 by rw [ticks_eq _ _ _ (by decide)]; ring]
  have i0 : index A t = 0 := by
    have lt := index_lt A t
    rw [one] at lt
    omega
  have cache : b out = ScoreRAM.score 0 y (rows A t ⟨0, by decide⟩) :=
    r.cache ⟨0, by decide⟩
  have val : b out = ∑ i, y i ^ 2 := by
    simp [cache, ScoreRAM.score, ScoreRAM.square, ScoreRAM.dot]
  refine ⟨path.runs ⟨by simp [r.id, i0], by simp [r.ptr], r.free, val, ?_, r.selected, r.keep⟩,
    path.writes⟩
  simp [r.value, val, ScoreRAM.score, ScoreRAM.square, ScoreRAM.dot]

/-- A constant cache needs no positive score. This includes all zero
matrix and target data, with arbitrary signed candidate rows. -/
theorem constant_scores (scale : Scaled A t X y e) (order : Ordered A t Z)
    (l : Layout p q a out m n k) (h : Handoff p q a out X y Z s)
    (same : ∀ i j, ScoreRAM.score X y (Z i) = ScoreRAM.score X y (Z j)) :
    Runs (arena s p q a out m n k) text s (ticks m n k) (writes out k) (fun b =>
      b 33 = 0 ∧ b 202 = (a : ℤ) ∧ b 204 = ((out+k : ℕ) : ℤ) ∧
      RowAt b a (best A t (table A)) ∧ b 220 = b out ∧
      ∀ i : Fin k, b (out+i.val) = b out) := by
  obtain ⟨b, path, r⟩ := exact_result (W := arena s p q a out m n k)
    scale order l le_rfl h le_rfl (ScoreRAM.window_fits ..)
  have eq (i j : Fin k) : b (out+i.val) = b (out+j.val) :=
    (r.cache i).trans ((same i j).trans (r.cache j).symm)
  obtain ⟨id, ptr, row⟩ := r.all_tied eq
  obtain ⟨i, _, _, val, _⟩ := r.winner
  have all (j : Fin k) : b (out+j.val) = b out := eq j ⟨0, order.positive⟩
  exact path.runs ⟨id, ptr, r.free, row, val.trans ((r.cache i).symm.trans (all i)), all⟩

theorem all_zero (order : Ordered (0 : Basis m n) 0 Z)
    (l : Layout p q a out m n k) (h : Handoff p q a out (0 : IntTable m n) 0 Z s) :
    Runs (arena s p q a out m n k) text s (ticks m n k) (writes out k) (fun b =>
      b 33 = 0 ∧ b 202 = (a : ℤ) ∧ b 204 = ((out+k : ℕ) : ℤ) ∧ b 220 = 0 ∧
      RowAt b a (best (0 : Basis m n) 0 (table 0)) ∧ ∀ i : Fin k, b (out+i.val) = 0) := by
  have scale : Scaled (0 : Basis m n) 0 0 0 1 := ⟨by decide, by simp, by simp⟩
  obtain ⟨b, path, r⟩ := exact_result (W := arena s p q a out m n k)
    scale order l le_rfl h le_rfl (ScoreRAM.window_fits ..)
  have zero (z : Spec.Coeff n) : ScoreRAM.score (0 : IntTable m n) 0 z = 0 := by
    simp [ScoreRAM.score, ScoreRAM.square, ScoreRAM.dot]
  have cache (i : Fin k) : b (out+i.val) = 0 := (r.cache i).trans (zero _)
  obtain ⟨id, ptr, row⟩ := r.all_tied (fun i j => (cache i).trans (cache j).symm)
  exact path.runs ⟨id, ptr, r.free, r.value.trans (zero _), row, cache⟩

theorem no_rows {A : Basis 0 n} {t : Fin 0 → ℚ}
    (order : Ordered A t Z) (l : Layout p q a out 0 n k) (ports : Ports p q a out 0 n k s)
    (data : Edge.TableAt s a Z) :
    Runs (arena s p q a out 0 n k) text s (k*24+11) (writes out k) (fun b =>
      b 33 = 0 ∧ b 202 = (a : ℤ) ∧ b 204 = ((out+k : ℕ) : ℤ) ∧
      RowAt b a (best A t (table A)) ∧ b 220 = 0 ∧ ∀ i : Fin k, b (out+i.val) = 0) := by
  let B : IntTable 0 n := 0
  let v : Fin 0 → ℤ := 0
  have h : Handoff p q a out B v Z s :=
    ⟨ports, fun i => Fin.elim0 i, fun i => Fin.elim0 i, data⟩
  have scale : Scaled A t B v 1 := ⟨by decide, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  obtain ⟨b, path, r⟩ := exact_result (W := arena s p q a out 0 n k)
    scale order l le_rfl h le_rfl (ScoreRAM.window_fits ..)
  have zero (z : Spec.Coeff n) : ScoreRAM.score B v z = 0 := by simp [ScoreRAM.score]
  have cache (i : Fin k) : b (out+i.val) = 0 := (r.cache i).trans (zero _)
  obtain ⟨id, ptr, row⟩ := r.all_tied (fun i j => (cache i).trans (cache j).symm)
  rw [show k*24+11 = ticks 0 n k by rw [ticks_eq _ _ _ order.positive]; simp]
  exact path.runs ⟨id, ptr, r.free, row, r.value.trans (zero _), cache⟩

#print axioms singleton
#print axioms zero_rank
#print axioms constant_scores
#print axioms all_zero
#print axioms no_rows

end CVPRelease.TinyChoose
