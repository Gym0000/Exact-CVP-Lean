import ExactCVP.ReleaseWarmTargetsPacked

/-!
# Boundary executions on arbitrary memory

A zero row count uses only the guard and control cell. A zero column
count still computes and stores both answers. Exact cancellation yields
the unique canonical pair 0/1.
-/

namespace CVPRelease.WarmTargets

open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm renaming Program → Host, State → Cpu, run → executeFor,
  addressBits → addrBits, Memory → Mem, bits → wordBits
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec ActualTags

open RSA.RAM.Lib.Build (Trace)

variable {W : Window} {s : Mem} {m n b p : ℕ} {d : Bases}
  {B : Basis m n} {t : Fin m → ℚ} {w : Fin n → Bool}

/-- No constraint at all on the tape, pointers or array contents. -/
theorem no_rows (room : ctl < W.hi) (zero : s 207 = 0) :
    Trace W {ctl} targets s (s.update ctl 1) 3 :=
  Writer.loop_done (r := ⟨207, by decide⟩) room (Finset.mem_singleton_self _)
    (by change ¬0 < s 207; omega)
    (by change wordBits (s 207) ≤ _; rw [zero]; exact Nat.zero_le _)

theorem empty_runs (room : ctl < W.hi) (zero : s 207 = 0) :
    Runs W targets s 3 {ctl} (fun z => z = s.update ctl 1) := by
  have path := no_rows room zero
  exact ⟨_, 3, path.steps, le_rfl, rfl, path.frame, path.writes⟩

/-- Signs, positivity and reduced form of a physical output, even at zero. -/
theorem PairAt.canonical {q : ℚ} (h : PairAt s p q) :
    0 < s (p+1) ∧ Nat.Coprime (s p).natAbs (s (p+1)).toNat ∧
    (s p < 0 ↔ q < 0) ∧ (s p = 0 ↔ q = 0) ∧ (q = 0 → s p = 0 ∧ s (p+1) = 1) := by
  rw [h.num, h.den, Int.toNat_natCast]
  refine ⟨by exact_mod_cast q.den_pos, q.reduced, ?_, Rat.num_eq_zero, ?_⟩
  · rw [← not_le, ← not_le, Rat.num_nonneg]
  · rintro rfl
    decide

/-- Even when the two leading or subsequent query entries tie, both
arrays contain their own full pair. -/
theorem Result.tie (h : Result d b B t w s) (i : Fin m) (tie : t i = 0) :
    PairAt s (d.left+2*i.val) (-selected (B i) w n / 2) ∧
    PairAt s (d.right+2*i.val) (-selected (B i) w n / 2) := by
  obtain ⟨l, r⟩ := queries_row B t w i
  rw [tie, zero_add] at l
  exact ⟨l ▸ h.left i, r ▸ h.right i⟩

theorem Result.no_shift (h : Result d b B t w s) (zero : ∀ i, selected (B i) w n = 0) :
    ArrayAt s d.left t ∧ ∀ i : Fin m, s (d.right+2*i.val) = 0 ∧ s (d.right+2*i.val+1) = 1 := by
  constructor
  · intro i
    have left := h.left i
    simpa [(queries_row B t w i).1, zero] using left
  · intro i
    apply (h.right i).canonical.2.2.2.2
    simp [(queries_row B t w i).2, zero]

/-- No tape or matrix cells are needed. This covers the 0 by 0 case too. -/
theorem no_columns (B : Basis m 0) (w : Fin 0 → Bool) (place : Layout W d m 0)
    (wide : width 0 b ≤ W.width) (fields : ∀ i, Fits b (t i))
    (args : Regs s d 0 m) (tgt : ArrayAt s d.target t) :
    Runs W targets s (ticks m 0 b) (writes d.left d.right m) (fun z =>
      Result d b B t w z ∧ z 202 = s 202 ∧ ArrayAt z d.left t ∧
      ∀ i : Fin m, z (d.right+2*i.val) = 0 ∧ z (d.right+2*i.val+1) = 1) := by
  have sizes : Widths b B t := ⟨fun _ j => Fin.elim0 j, fields⟩
  have src : Inputs s d B t w := ⟨fun _ j => Fin.elim0 j, tgt, fun j => Fin.elim0 j⟩
  apply (targets_runs place wide sizes args src).result
  intro z _ out
  refine ⟨out, ?_, out.no_shift (fun i => selected_zero (B i) w)⟩
  simpa [Bases.advance, args.matrix] using out.regs.matrix

theorem all_false (place : Layout W d m n) (wide : width n b ≤ W.width)
    (fields : Widths b B t) (args : Regs s d n m)
    (src : Inputs s d B t (fun _ => false)) :
    Runs W targets s (ticks m n b) (writes d.left d.right m) (fun z =>
      Result d b B t (fun _ => false) z ∧ ArrayAt z d.left t ∧
      ∀ i : Fin m, z (d.right+2*i.val) = 0 ∧ z (d.right+2*i.val+1) = 1) := by
  apply (targets_runs place wide fields args src).result
  exact fun _ _ out => ⟨out, out.no_shift (fun _ => by simp [selected, bitLift])⟩

#print axioms no_rows
#print axioms empty_runs
#print axioms PairAt.canonical
#print axioms Result.tie
#print axioms no_columns
#print axioms all_false

end CVPRelease.WarmTargets
