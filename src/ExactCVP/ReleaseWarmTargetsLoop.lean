import ExactCVP.ReleaseWarmTargetsLayout

/-! # The outer countdown with a growing pair of canonical output arrays -/

namespace CVPRelease.WarmTargets

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, addressBits → addrBits
open LinftySVP.Algorithm.Structured.Op renaming instruction → instrOf, eval → evalOp,
  writeAddress → writtenAt

open Spec ActualTags

variable {W : Window} {s : Mem} {m n b k : ℕ} {d : Bases}
  {B : Basis m n} {t : Fin m → ℚ} {w : Fin n → Bool}

structure Progress (d : Bases) (b : ℕ) (B : Basis m n) (t : Fin m → ℚ)
    (w : Fin n → Bool) (k : ℕ) (s : Mem) : Prop where
  regs : Regs s (d.advance n (m-k)) n k
  input : Inputs s d B t w
  done : ∀ i : Fin m, i.val < m-k → Stored s d b B t w i

/-- The update performed by a compiled loop transfer is included even on exit. -/
theorem Progress.transfer (h : Progress d b B t w k s) (place : Layout W d m n) :
    Progress d b B t w k (s.update ctl 1) := by
  have keep (j : ℕ) (ne : j ≠ 256) := OutStream.transfer_keep s ne
  have ctrl : ctl ∈ writes d.left d.right m := by
    simp [mem_writes, mem_scratch, mem_computing, mem_folding, show ctl = 256 from rfl]
  have lu := place.left.low
  have lv := place.right.low
  refine ⟨⟨⟨(keep 200 (by decide)).trans h.regs.base, (keep 201 (by decide)).trans h.regs.len⟩,
    (keep 202 (by decide)).trans h.regs.matrix, (keep 203 (by decide)).trans h.regs.target,
    (keep 204 (by decide)).trans h.regs.left, (keep 205 (by decide)).trans h.regs.right,
    (keep 207 (by decide)).trans h.regs.count⟩,
    h.input.keep place ((SameOutside.refl _ s).update ctrl 1), ?_⟩
  intro i hi
  have saved := h.done i hi
  exact ⟨saved.left.keep (fun _ lo _ => keep _ (by omega)),
    saved.right.keep (fun _ lo _ => keep _ (by omega)), saved.leftBits, saved.rightBits⟩

theorem next_row (place : Layout W d m n) (wide : width n b ≤ W.width)
    (fields : Widths b B t) (hk : k < m) (h : Progress d b B t w (k+1) s) :
    Runs W row s (rowTicks n b) (writes d.left d.right m) (Progress d b B t w k) := by
  let i : Fin m := ⟨m-(k+1), by omega⟩
  have step : m-k = i.val+1 := by dsimp [i]; omega
  apply (row_runs place wide fields h.input i hk h.regs).mono (row_subset d i) le_rfl
  rintro z fr ⟨regs, stored⟩
  refine ⟨step.symm ▸ regs, h.input.keep place (fr.mono (row_subset d i)), ?_⟩
  intro j hj
  by_cases eq : j = i
  · exact eq.symm ▸ stored
  · have lt : j.val < i.val := by
      have ne : j.val ≠ i.val := fun e => eq (Fin.ext e)
      omega
    exact (h.done j lt).later place lt fr

/-- All words of both outputs, the two width certificates, retained inputs
and the cursor values after the last failed guard. -/
structure Result (d : Bases) (b : ℕ) (B : Basis m n) (t : Fin m → ℚ)
    (w : Fin n → Bool) (s : Mem) : Prop where
  regs : Regs s (d.advance n m) n 0
  input : Inputs s d B t w
  left : ArrayAt s d.left (queries B t w).1
  right : ArrayAt s d.right (queries B t w).2
  leftBits : ∀ i, Fits (width n b) ((queries B t w).1 i)
  rightBits : ∀ i, Fits (halfBits n b) ((queries B t w).2 i)

/-- Fixed code for every rectangle, including either dimension zero.
The only bounds read from RAM are the two dimensions. -/
theorem targets_runs (place : Layout W d m n) (wide : width n b ≤ W.width)
    (fields : Widths b B t) (args : Regs s d n m) (src : Inputs s d B t w) :
    Runs W targets s (ticks m n b) (writes d.left d.right m) (Result d b B t w) := by
  have ctrl : ctl ∈ writes d.left d.right m := by
    simp [mem_writes, mem_scratch, mem_computing, mem_folding, show ctl = 256 from rfl]
  have init : Progress d b B t w m s := by
    refine ⟨?_, src, fun _ e => False.elim (by omega)⟩
    rw [Nat.sub_self, advance_zero]
    exact args
  have run : Runs W targets s (ticks m n b) (writes d.left d.right m) (Progress d b B t w 0) :=
    Runs.countdown (r := r[207]) (I := Progress d b B t w)
      place.room ctrl place.count init (fun _ _ h => h.regs.count)
      (fun _ _ h => h.transfer place) (fun _ _ => next_row place wide fields)
  apply run.result
  intro z _ h
  have all (i : Fin m) := h.done i i.isLt
  exact ⟨h.regs, h.input, fun i => (all i).left, fun i => (all i).right,
    fun i => (all i).leftBits, fun i => (all i).rightBits⟩

#print axioms targets_runs

end CVPRelease.WarmTargets
