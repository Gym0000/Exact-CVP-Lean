import ExactCVP.ReleaseClipRAMSpace

/-! # Empty dimensions and an empty batch -/

namespace CVPRelease.ClipRAM

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun)

open Chunks (blockLog indirect)
open Edge (Observed Log loopLog)
open ScoreRAM (Traced)

variable {W : Window} {s y : Memory} {p q r m n u w : ℕ} {e : ℤ}
  {A : Spec.Basis m n} {X : IntTable m n} {z : Spec.Coeff n}
variable {l k : ℕ} {Z : IntTable l n}

theorem zero_score (lay : Layout W p q r m n) (h : Input p q r u e X z s)
    (scaled : Scaled A X e) (hx : FitsTable w X) (hz : Fits w z) (he : bits e ≤ w)
    (wide : width w m n u ≤ (W.env 0).width) (val : ScoreRAM.score X 0 z = 0) :
    Runs W clipText s (m*(10*n+23)+5*u+27) (writes q r m n) (fun y =>
      y 220 = 0 ∧ y 221 = threshold e u ∧ RowAt y q (0 : Fin m → ℤ) ∧
      RowAt y r z ∧ Moves.clip A u z = z) := by
  obtain ⟨_, path, out⟩ := clip_exact lay h scaled hx hz he wide
  have yes : Moves.inside A u z = true := (scaled.le_iff ..).mp (by rw [val]; exact sq_nonneg _)
  have keep : Moves.clip A u z = z := by rw [Moves.clip, ite_eq_left yes]
  rw [ticks_eq, yes, ite_eq_left rfl, Nat.add_zero] at path
  exact path.runs ⟨out.score.trans val, out.init.limit, out.init.target, keep ▸ out.output, keep⟩

theorem no_rows {A : Spec.Basis 0 n} {X : IntTable 0 n}
    (lay : Layout W p q r 0 n) (h : Input p q r u e X z s) (pos : 0 < e)
    (hz : Fits w z) (he : bits e ≤ w) (wide : width w 0 n u ≤ (W.env 0).width) :
    Runs W clipText s (5*u+27) (writes q r 0 n) (fun y =>
      y 220 = 0 ∧ y 221 = threshold e u ∧ RowAt y r z ∧ Moves.clip A u z = z) := by
  have run := zero_score lay h (A := A) ⟨pos, fun i => Fin.elim0 i⟩
    (fun i => Fin.elim0 i) hz he wide (by simp [ScoreRAM.score])
  rw [Nat.zero_mul, Nat.zero_add] at run
  exact run.result (fun _ _ result => ⟨result.1, result.2.1, result.2.2.2⟩)

theorem no_columns {A : Spec.Basis m 0} {X : IntTable m 0} {z : Spec.Coeff 0}
    (lay : Layout W p q r m 0) (h : Input p q r u e X z s) (pos : 0 < e)
    (he : bits e ≤ w) (wide : width w m 0 u ≤ (W.env 0).width) :
    Runs W clipText s (m*23+5*u+27) (writes q r m 0) (fun y =>
      y 220 = 0 ∧ y 221 = threshold e u ∧ RowAt y q (0 : Fin m → ℤ) ∧
      RowAt y r z ∧ Moves.clip A u z = z) :=
  zero_score (A := A) lay h ⟨pos, fun _ j => Fin.elim0 j⟩ (fun _ j => Fin.elim0 j) (fun j => Fin.elim0 j)
    he wide (by simp [ScoreRAM.score, ScoreRAM.square, ScoreRAM.dot])

theorem empty_batch {Z : IntTable 0 n} (lay : BatchLayout W p q r m n 0)
    (h : BatchInput p q r u e X Z s) (scaled : Scaled A X e) (hx : FitsTable w X)
    (he : bits e ≤ w) (wide : batchWidth w m n u 0 ≤ (W.env 0).width) :
    Runs W batchText s (6*m+5*u+20) (batchWrites q r m n 0) (fun y =>
      Initialized q m u e y ∧ List.ofFn (Edge.tableView y r 0 n) = Moves.keep A u []) := by
  have run := (batch_run lay h scaled hx (fun i => Fin.elim0 i) he wide).1
  rw [batchBudget, Nat.zero_mul, Nat.add_zero] at run
  exact run.result (fun _ _ result => ⟨result.1.init, by simp [Moves.keep]⟩)

#print axioms no_rows
#print axioms zero_score
#print axioms no_columns
#print axioms empty_batch

end CVPRelease.ClipRAM
