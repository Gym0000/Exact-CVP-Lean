import ExactCVP.ReleaseWarmClearPack

/-!
# One paid materialization, denominator call and Gram handoff

Only the high-memory scale is part of the permanent result. The product
register of the kernel is free to change as soon as the side is complete.
-/

namespace CVPRelease.WarmClear

open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun RowAt TableAt)
open Spec (Basis fractions rows)
open ActualTags (queries bitLift)

open GramScale (columns rhs)
variable {W : Window} {s u : Memory} {p q r m n b z c : ℕ} {e : Fin 256}
  {B : Basis m n} {t : Fin m → ℚ}

structure Cleared (p : ℕ) (B : Basis m n) (t : Fin m → ℚ) (s : Memory) : Prop where
  fields : WordsAt s p ((CVPRelease.Input.fields B t).drop 2)
  integers : RowAt s (scoreBase p m n) (DenomRAM.scaled (DenomRAM.pairs B t))
  packed : GramRAM.Packed s (gramBase p m n) (columns B t) (rhs B t)
  scale : s (scaleAt p m n) = (Twice.inputDen B t : ℤ)

theorem Cleared.keep (h : Cleared p B t s) (low : 257 < p) (sep : afterSide p m n ≤ c)
    (fr : SameOutside (writes c z) s u) : Cleared p B t u := by
  have hs : 257 < scoreBase p m n := by unfold scoreBase; omega
  have hg : 257 < gramBase p m n := by unfold gramBase; omega
  have hd : 257 < scaleAt p m n := by unfold scaleAt; omega
  have hstop : scaleAt p m n < c := sep
  unfold afterSide scaleAt gramBase scoreBase at sep
  refine ⟨keep_words fr low ?_ h.fields, keep_row fr hs ?_ h.integers,
    keep_packed fr hg hstop.le h.packed, (keep_before fr _ hd hstop).trans h.scale⟩
  · rw [DenomRAM.after_length]; omega
  · unfold scoreBase; omega

theorem pair_fits (h : WarmTargets.Widths b B t) : DenomRAM.Fits b (DenomRAM.pairs B t) :=
  DenomRAM.pairs_fit h.matrix h.target

theorem gram_small (h : WarmTargets.Widths b B t) :
    GramRAM.Small (DenomRAM.workBits (m*n+m) b) (columns B t) (rhs B t) := by
  have aux (j : Fin (m*n+m)) := (DenomRAM.scaled_bits (DenomRAM.pairs B t) j).trans
    (DenomRAM.payload_le (pair_fits h))
  constructor
  · intro j i
    have v := aux (Fin.castAdd m (DenomRAM.offset i j))
    rw [DenomRAM.public_scaled, DenomRAM.matrix_index] at v
    exact v
  · intro i
    have v := aux (Fin.natAdd (m*n) i)
    rw [DenomRAM.public_scaled, DenomRAM.target_index] at v
    exact v

theorem denom_sub (p m n : ℕ) :
    DenomRAM.writes (scoreBase p m n) (m*n+m) ⊆ writes (scoreBase p m n) (gramBase p m n) := by
  intro i hi
  rw [DenomRAM.mem_writes] at hi
  rw [mem_writes, mem_bank, gramBase]
  omega

/-- The intermediate state still carries all of DenomRAM's descriptors. -/
structure Scored (p : ℕ) (B : Basis m n) (t : Fin m → ℚ) (s : Memory) : Prop where
  shared : DenomRAM.Shared B t p (scoreBase p m n) s
  gram : PackInput (scoreBase p m n) (columns B t) (rhs B t) s

theorem clearing_exact (space : SideSpace W p q r m n) (input : Input e p q r B t s)
    (slot : e.val = 204 ∨ e.val = 205) (bounds : WarmTargets.Widths b B t)
    (wide : b ≤ W.width) (cap : (m*n+m)*b ≤ W.width) :
    ∃ a u, ExactRun W (stage e) s a (stageTicks m n) (writes p (gramBase p m n)) ∧
      ExactRun W DenomRAM.denomText a u (DenomRAM.ticks (m*n+m)) (writes p (gramBase p m n)) ∧
      Scored p B t u := by
  obtain ⟨a, path, staged⟩ := stage_exact space input slot bounds wide
  have ready := DenomRAM.parsed_ready staged.args staged.fields
  obtain ⟨u, kernel, out⟩ := DenomRAM.kernel_exact space.layout ready
    (DenomRAM.fits_env (pair_fits bounds) cap)
  have shared := DenomRAM.shared_of_frame space.layout staged.fields kernel.frame out
  have pass := kernel.enlarge DenomRAM.footprint_subset
  have low := space.low
  have hd := space.layout.dstLow
  have le : p ≤ scoreBase p m n := Nat.le_add_right ..
  have first := path.enlarge (writes_sub le_rfl (show scoreBase p m n ≤ gramBase p m n from
    Nat.le_add_right ..))
  have last := pass.enlarge (Finset.Subset.trans (denom_sub p m n) (writes_sub le le_rfl))
  have fr := first.frame.trans last.frame
  refine ⟨a, u, first, last, shared,
    (fr 209 (by rw [mem_writes, mem_bank]; omega)).trans input.height,
    (fr 201 (by rw [mem_writes, mem_bank]; omega)).trans input.cols,
    out.input.dest, out.input.count,
    (pass.frame 40 (by rw [DenomRAM.mem_writes]; omega)).trans staged.rect,
    shared.prepared.matrix t 0, shared.prepared.left⟩

theorem finish_exact (space : SideSpace W p q r m n) (h : Scored p B t s)
    (bounds : WarmTargets.Widths b B t) (cap : (m*n+m)*b ≤ W.width) :
    ∃ u, ExactRun W (.seq packGram (block closeOps)) s u (packTicks m n + 3)
      (writes (gramBase p m n) (afterSide p m n)) ∧
      u 213 = (afterSide p m n : ℤ) ∧ Cleared p B t u := by
  have lo := space.low
  have hs := space.layout.dstLow
  have hg : 257 < gramBase p m n := by unfold gramBase; omega
  have hd : 257 < scaleAt p m n := by unfold scaleAt; omega
  have hi : scaleAt p m n + 1 ≤ W.hi := space.top
  have we : DenomRAM.workBits (m*n+m) b ≤ (W.env 0).width := by
    exact max_le (WarmTargets.one_width W) (cap.trans (WarmTargets.env_width W))
  have small := gram_small bounds
  have narrow : GramRAM.Small (W.env 0).width (columns B t) (rhs B t) :=
    ⟨fun j i => (small.1 j i).trans we, fun i => (small.2 i).trans we⟩
  obtain ⟨a, pack, ptr, gram, product⟩ :=
    pack_exact (p := gramBase p m n) hs space.cols rfl (Nat.le_of_succ_le hi) h.gram narrow
  have bound := (h.shared.written.bounds (pair_fits bounds)).1.trans we
  have den := h.shared.prepared.common
  rw [den] at bound
  obtain ⟨u, close, scale, free⟩ := close_exact hd hi ptr (product.trans den) bound
  have path := (pack.enlarge (writes_sub le_rfl (show scaleAt p m n ≤ afterSide p m n from
    Nat.le_succ _))).seq (close.enlarge (writes_sub (Nat.le_add_right ..) le_rfl))
  refine ⟨u, path, free, keep_words path.frame lo ?_ h.shared.preserved,
    keep_row path.frame hs le_rfl h.shared.written.table,
    keep_packed close.frame hg le_rfl gram, scale⟩
  rw [DenomRAM.after_length]
  exact Nat.le_add_right ..

/-- The core call works for any rectangular rational instance supplied in
the warm convention. It uses only the field bound for its analysis. -/
theorem side_exact (space : SideSpace W p q r m n) (input : Input e p q r B t s)
    (slot : e.val = 204 ∨ e.val = 205) (bounds : WarmTargets.Widths b B t)
    (wide : b ≤ W.width) (cap : (m*n+m)*b ≤ W.width) :
    ∃ u, ExactRun W (side e) s u (sideTicks m n) (writes p (afterSide p m n)) ∧
      u 213 = (afterSide p m n : ℤ) ∧ Cleared p B t u := by
  obtain ⟨a, v, first, mid, scored⟩ := clearing_exact space input slot bounds wide cap
  have le : p ≤ gramBase p m n := by unfold gramBase scoreBase; omega
  have le' : gramBase p m n ≤ afterSide p m n := by unfold afterSide scaleAt; omega
  obtain ⟨u, last, free, done⟩ := finish_exact space scored bounds cap
  have sub := writes_sub (p := p) le_rfl le'
  exact ⟨u, (first.enlarge sub).seq ((mid.enlarge sub).seq (last.enlarge (writes_sub le le_rfl))),
    free, done⟩

#print axioms clearing_exact
#print axioms finish_exact
#print axioms side_exact

end CVPRelease.WarmClear
