import ExactCVP.ReleaseDistinctRowsPlaced

/-! # Empty and constant tables on the full machine -/

namespace CVPRelease.DistinctRows

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem
open Split (IntTable)

variable {W : Window} {m v u : Mem} {n d w p k src : ℕ} {B : Bases}
variable {X : IntTable n d} {Y : IntTable n p}

theorem empty_run (lay : Layout W B 0 d d) (args : Args m B 0 d w)
    (hw : width 0 d w ≤ W.width) :
    Runs W distinctRows m (59 + 6*w + 27*((w+1)*d)) (writes B 0 0 d)
      (fun v => v 22 = 0 ∧ Materialized v B.dest ([] : List (Fin d → ℤ)) ∧
        ∀ a, 256 < a → v a = m a) := by
  rw [show 59 + 6*w + 27*((w+1)*d) = ticks 0 d w by simp [ticks_formula]]
  apply (distinctRows_from_memory lay args (by simp) hw).result
  intro v _ h
  have mat : Materialized v B.dest ([] : List (Fin d → ℤ)) := by
    simpa [TableRows.distinct] using h.rows
  refine ⟨by simpa using mat.count, mat, ?_⟩
  intro a ha
  exact h.saved.caller a ha (by simp [workspace]) (by simp [chosen])

/-- Even when every row is identical there is a unique surviving ID,
namely the final input position. The rest of the destination is untouched. -/
theorem constant_run {A : IntTable (n+1) d}
    (lay : Layout W B (n+1) d d) (input : Input B w A m)
    (fit : Edge.FitsTable w A) (hw : width (n+1) d w ≤ W.width)
    (same : ∀ i, A i = A (Fin.last n)) :
    Runs W distinctRows m (ticksFor (n+1) d w 1) (writes B (n+1) 1 d)
      (fun v => Result m B w A v ∧ v 22 = 1 ∧ v B.ids = (n : ℤ) ∧
        Materialized v B.dest [A (Fin.last n)] ∧
        ∀ j, d ≤ j → j < (n+1)*d → v (B.dest+j) = m (B.dest+j)) := by
  have eq : chosen w A = [Fin.last n] :=
    StableLast.lastIDs_constant (fun i => (PackRows.keys_eq_iff fit i _).mpr (same i))
  have h := distinctRows_run_precise lay input fit hw
  rw [eq] at h
  apply h.result
  intro v _ r
  have mat := r.rows
  rw [← r.order, eq, List.map_singleton] at mat
  have words : Radix.IDs v B.ids (chosen w A) := Radix.ids_iff.mpr r.selected.output.words
  rw [eq] at words
  have tail := r.saved.tail
  rw [eq] at tail
  exact ⟨r, by simpa using mat.count, by simpa using words 0 (by simp), mat, by simpa using tail⟩

theorem zero_dim_run {A : IntTable (n+1) 0}
    (lay : Layout W B (n+1) 0 0) (args : Args m B (n+1) 0 w)
    (hw : width (n+1) 0 w ≤ W.width) :
    Runs W distinctRows m (ticksFor (n+1) 0 w 1) (writes B (n+1) 1 0)
      (fun v => Result m B w A v ∧ v 22 = 1 ∧ v B.ids = (n : ℤ) ∧
        Materialized v B.dest [A (Fin.last n)]) := by
  have input : Input B w A m := ⟨args, fun _ j => Fin.elim0 j⟩
  apply (constant_run lay input (fun _ j => Fin.elim0 j) hw
    (fun _ => funext fun j => Fin.elim0 j)).result
  rintro v _ ⟨h, count, id, rows, _⟩
  exact ⟨h, count, id, rows⟩

theorem zero_width_run {A : IntTable (n+1) d}
    (lay : Layout W B (n+1) d d) (input : Input B 0 A m)
    (fit : Edge.FitsTable 0 A) (hw : width (n+1) d 0 ≤ W.width) :
    Runs W distinctRows m (ticksFor (n+1) d 0 1) (writes B (n+1) 1 d)
      (fun v => Result m B 0 A v ∧ v 22 = 1 ∧ v B.ids = (n : ℤ) ∧
        Materialized v B.dest [fun _ : Fin d => (0 : ℤ)]) := by
  have zero (i : Fin (n+1)) : A i = fun _ => 0 := by
    funext j
    have small := PackRows.fits_iff.mp (fit i j)
    rw [pow_zero, abs_lt] at small
    omega
  apply (constant_run lay input fit hw (fun i => (zero i).trans (zero _).symm)).result
  rintro v _ ⟨h, count, id, rows, _⟩
  exact ⟨h, count, id, by rw [zero] at rows; exact rows⟩

namespace Boundary

/-- All bases at the exclusive limit, including both empty payloads. -/
theorem empty_at_limit (args : Args m (adjacent 258 0 0) 0 0 0) :
    Runs (⟨258, 258, 0, by decide⟩ : Window) distinctRows m 59 (writes (adjacent 258 0 0) 0 0 0)
      (fun v => v 22 = 0 ∧ Materialized v 258 ([] : List (Fin 0 → ℤ)) ∧
        ∀ a, 256 < a → v a = m a) :=
  empty_run (W := ⟨258, 258, 0, by decide⟩) (Layout.adjacent_layout
    (base := 258) (by decide) (by decide)) args (by decide)

end Boundary

#print axioms empty_run
#print axioms constant_run
#print axioms zero_dim_run
#print axioms zero_width_run
#print axioms Boundary.empty_at_limit

end CVPRelease.DistinctRows
