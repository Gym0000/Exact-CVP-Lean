import ExactCVP.ReleaseWarmClearCode

/-!
# Materializing a rectangular public table from two disjoint transfers

The matrix and target need not be adjacent on entry. Their original
exclusive ends are read from the warm return registers. The result is
the actual header-stripped input to the two-pass denominator kernel.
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

variable {W : Window} {s u : Memory} {p q r m n b : ℕ} {e : Fin 256}
  {B : Basis m n} {t : Fin m → ℚ}

structure SideSpace (W : Window) (p q r m n : ℕ) : Prop where
  matrix : 257 < q
  target : 257 < r
  matEnd : q + 2*(m*n) ≤ p
  tgtEnd : r + 2*m ≤ p
  cols : n ≤ W.hi
  top : afterSide p m n ≤ W.hi

theorem SideSpace.low (h : SideSpace W p q r m n) : 257 < p := by
  have := h.matrix
  have := h.matEnd
  omega

theorem SideSpace.raw (h : SideSpace W p q r m n) : scoreBase p m n ≤ W.hi := by
  have := h.top
  unfold afterSide scaleAt gramBase at this
  omega

theorem SideSpace.layout (h : SideSpace W p q r m n) :
    DenomRAM.Layout W p (scoreBase p m n) (m*n+m) := by
  have := h.low
  have top := h.top
  unfold afterSide scaleAt gramBase at top
  exact ⟨h.low, by unfold scoreBase; omega, h.raw, by omega, apart_disjoint (.inl le_rfl)⟩

structure Input (e : Fin 256) (p q r : ℕ) (B : Basis m n) (t : Fin m → ℚ)
    (s : Memory) : Prop where
  height : s 209 = (m : ℤ)
  cols : s 201 = (n : ℤ)
  next : s 213 = (p : ℤ)
  matEnd : s 202 = ((q+2*(m*n) : ℕ) : ℤ)
  tgtEnd : s e.val = ((r+2*m : ℕ) : ℤ)
  matrix : WordsAt s q (fractions (rows B))
  target : WordsAt s r (fractions (List.ofFn t))

structure Staged (p : ℕ) (B : Basis m n) (t : Fin m → ℚ) (s : Memory) : Prop where
  args : DenomRAM.Args p (scoreBase p m n) (m*n+m) s
  rect : s 40 = ((m*n : ℕ) : ℤ)
  fields : WordsAt s p ((CVPRelease.Input.fields B t).drop 2)
  next : s 213 = (scoreBase p m n : ℤ)

theorem raw_length (B : Basis m n) : (fractions (rows B)).length = 2*(m*n) := by
  rw [Wire.fractions_length, Wire.rows_length B]

theorem vec_length (t : Fin m → ℚ) : (fractions (List.ofFn t)).length = 2*m := by
  rw [Wire.fractions_length, List.length_ofFn]

theorem raw_widths (bounds : WarmTargets.Widths b B t) :
    OutStream.Widths (fractions (rows B)) b := by
  apply OutStream.fraction_widths
  intro v hv
  obtain ⟨i, j, rfl⟩ := Wire.mem_rows.mp hv
  exact bounds.matrix i j

theorem head_sub {z : ℕ} : headRegs ⊆ writes p z :=
  Finset.Subset.trans (show headRegs ⊆ bank by decide) Finset.subset_union_left

theorem stage_exact (space : SideSpace W p q r m n) (input : Input e p q r B t s)
    (slot : e.val = 204 ∨ e.val = 205) (bounds : WarmTargets.Widths b B t) (wide : b ≤ W.width) :
    ∃ u, ExactRun W (stage e) s u (stageTicks m n) (writes p (scoreBase p m n)) ∧
      Staged p B t u := by
  have low := space.low
  have high := space.raw
  have stop : p+2*(m*n)+2*m = scoreBase p m n := by unfold scoreBase; omega
  have cap : p+2*(m*n) ≤ W.hi := by omega
  obtain ⟨a, init, h⟩ := header_exact low space.cols high input.height input.cols input.next
  have init' := init.enlarge (head_sub (p := p) (z := scoreBase p m n))
  have mat := keep_words init'.frame space.matrix (by rw [raw_length]; exact space.matEnd)
    input.matrix
  have address := (init.frame 202 (by decide)).trans input.matEnd
  obtain ⟨v, matPath, next, copied⟩ :=
    copy_words (e := r[202]) (r := r[41]) space.matrix space.matEnd cap address h.mat
      (by decide) h.next (raw_length B) mat (raw_widths bounds) wide
  have sub₁ : scanWrites p (p+2*(m*n)) ⊆ writes p (scoreBase p m n) :=
    scan_sub le_rfl (by omega)
  have keep := scan_keep matPath.frame low
  have fr := init'.frame.trans (matPath.frame.mono sub₁)
  have target := keep_words fr space.target (by rw [vec_length]; exact space.tgtEnd) input.target
  have endptr := (fr e.val (by rw [mem_writes, mem_bank]; omega)).trans input.tgtEnd
  have len := (keep 42 (by decide) (by decide) (by decide)).trans h.tgt
  have sep : r+2*m ≤ p+2*(m*n) := space.tgtEnd.trans (Nat.le_add_right ..)
  obtain ⟨u, tgtPath, last, tgt⟩ :=
    copy_words (e := e) (r := r[42]) space.target sep (by omega) endptr len (by decide)
      next (vec_length t) target (WarmTargets.array_bound bounds.target) wide
  have sub₂ : scanWrites (p+2*(m*n)) (p+2*(m*n)+2*m) ⊆ writes p (scoreBase p m n) :=
    scan_sub (by omega) stop.le
  have path := init'.seq ((matPath.enlarge sub₁).seq (tgtPath.enlarge sub₂))
  have saved := keep_words (tgtPath.frame.mono (scan_sub le_rfl le_rfl)) low
    (by rw [raw_length]) copied
  have kept (i : ℕ) (lo : 40 ≤ i) (hi : i ≤ 212) : u i = a i :=
    (scan_keep tgtPath.frame (by omega) i lo (by omega) (by omega)).trans
      (keep i lo (by omega) (by omega))
  rw [stop] at last
  refine ⟨u, path,
    ⟨(kept 210 (by decide) (by decide)).trans h.len,
     (kept 211 (by decide) (by decide)).trans h.raw,
     (kept 212 (by decide) (by decide)).trans h.dst⟩,
    (kept 40 le_rfl (by decide)).trans h.rect, ?_, last⟩
  rw [DenomRAM.after_header, DenomRAM.flat_order, fractions, List.flatMap_append]
  apply OutStream.words_append saved
  rw [raw_length]
  exact tgt

#print axioms stage
#print axioms stage_exact

end CVPRelease.WarmClear
