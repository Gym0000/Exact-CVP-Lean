import ExactCVP.ReleaseWarmClearSide

/-! # Both sides of a single warm return, with a single allocation cursor -/

namespace CVPRelease.WarmClear

open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun RowAt TableAt)
open Spec (Basis fractions rows)
open ActualTags (queries bitLift)

open WarmTargets (Bases)

def width (m n b : ℕ) := (m*n+m+1) * WarmTargets.width n b

def window (f m n b : ℕ) : Window := ⟨258, limit f m n, width m n b, by decide⟩

def footprint (f m n : ℕ) := writes f (limit f m n)

structure Result (d : Bases) (f b : ℕ) {m n : ℕ} (B : Basis m n) (t : Fin m → ℚ)
    (w : Fin n → Bool) (s : Memory) : Prop where
  warm : WarmTargets.Result d b B t w s
  height : s 209 = (m : ℤ)
  next : s 213 = (limit f m n : ℤ)
  shift : RowAt s f (bitLift w)
  left : Cleared (leftBase f n) B (queries B t w).1 s
  right : Cleared (rightBase f m n) B (queries B t w).2 s

variable {W : Window} {s u : Memory} {d : Bases} {f z m n b : ℕ}
  {B : Basis m n} {t : Fin m → ℚ} {w : Fin n → Bool}

theorem first_width (n b : ℕ) : b ≤ WarmTargets.width n b := by
  unfold WarmTargets.width
  omega

theorem widths (h : WarmTargets.Result d b B t w s)
    (matrix : ∀ i j, WarmTargets.Fits b (B i j)) :
    WarmTargets.Widths (WarmTargets.width n b) B (queries B t w).1 ∧
    WarmTargets.Widths (WarmTargets.width n b) B (queries B t w).2 := by
  have mat (i : Fin m) (j : Fin n) : WarmTargets.Fits (WarmTargets.width n b) (B i j) :=
    ⟨(matrix i j).1.trans (first_width n b), (matrix i j).2.trans (first_width n b)⟩
  have le : WarmTargets.halfBits n b ≤ WarmTargets.width n b := by
    unfold WarmTargets.width; omega
  exact ⟨⟨mat, h.leftBits⟩, mat,
    fun i => ⟨(h.rightBits i).1.trans le, (h.rightBits i).2.trans le⟩⟩

theorem keep_warm_reg (low : 257 < f) (fr : SameOutside (writes f z) s u)
    (i : ℕ) (lo : 200 ≤ i) (hi : i ≤ 209) : u i = s i :=
  fr i (by rw [mem_writes, mem_bank]; omega)

theorem keep_warm (place : WarmTargets.Layout W d m n) (alloc : W.hi ≤ f)
    (fr : SameOutside (writes f z) s u) (h : WarmTargets.Result d b B t w s) :
    WarmTargets.Result d b B t w u := by
  have old (i : ℕ) (lo : 257 < i) (hi : i < W.hi) : u i = s i :=
    keep_before fr i lo (hi.trans_le alloc)
  have tp := place.tape
  have lp := tp.low
  have ep := tp.high
  have reg := keep_warm_reg (by omega) fr
  refine ⟨⟨⟨(reg 200 le_rfl (by decide)).trans h.regs.base,
    (reg 201 (by decide) (by decide)).trans h.regs.len⟩,
    (reg 202 (by decide) (by decide)).trans h.regs.matrix,
    (reg 203 (by decide) (by decide)).trans h.regs.target,
    (reg 204 (by decide) (by decide)).trans h.regs.left,
    (reg 205 (by decide) (by decide)).trans h.regs.right,
    (reg 207 (by decide) (by decide)).trans h.regs.count⟩, ⟨?_, ?_, ?_⟩, ?_, ?_,
    h.leftBits, h.rightBits⟩
  · exact h.input.matrix.keep fun i l r => old i (place.matrix.low.trans_le l)
      (r.trans_le place.matrix.high)
  · exact h.input.target.keep fun i l r => old i (place.target.low.trans_le l)
      (r.trans_le place.target.high)
  · exact fun i => (old _ (by omega) (by omega)).trans (h.input.tape i)
  · exact h.left.keep fun i l r => old i (place.left.low.trans_le l) (r.trans_le place.left.high)
  · exact h.right.keep fun i l r => old i (place.right.low.trans_le l) (r.trans_le place.right.high)

theorem matrix_end (m n : ℕ) : 2*n*m = 2*(m*n) := by ring

theorem warm_clear_exact (place : WarmTargets.Layout W d m n) (alloc : W.hi ≤ f)
    (h : WarmTargets.Result d b B t w s) (matrix : ∀ i j, WarmTargets.Fits b (B i j))
    (height : s 209 = (m : ℤ)) (free : s 213 = (f : ℤ)) :
    ∃ u, ExactRun (window f m n b) text s u (ticks m n) (footprint f m n) ∧
      Result d f b B t w u := by
  let H := window f m n b
  have tlow := place.tape.low
  have tend := place.tape.high.trans alloc
  have low : 257 < f := by omega
  have left : f ≤ leftBase f n := Nat.le_add_right ..
  have right : leftBase f n ≤ rightBase f m n := by rw [rightBase, after_eq]; omega
  have last : rightBase f m n ≤ H.hi := by
    change rightBase f m n ≤ afterSide (rightBase f m n) m n
    rw [after_eq]; omega
  have endMat := place.matrix.high.trans alloc
  rw [matrix_end] at endMat
  have cols : n ≤ H.hi := by omega
  have wide : WarmTargets.width n b ≤ H.width := by
    change _ ≤ (m*n+m+1)*WarmTargets.width n b
    rw [Nat.succ_mul]; omega
  have cap : (m*n+m)*WarmTargets.width n b ≤ H.width :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  obtain ⟨wl, wr⟩ := widths h matrix
  obtain ⟨a, decode, ptr, bits⟩ := shift_exact (W := H) tlow tend (right.trans last)
    h.regs.toArgs h.input.tape free
  have first := decode.enlarge (scan_sub (p := f) (z := leftBase f n) le_rfl le_rfl)
  have ha := keep_warm place alloc first.frame h
  have ma := (keep_warm_reg low first.frame 209 (by decide) le_rfl).trans height
  have lspace : SideSpace H (leftBase f n) d.matrix d.left m n :=
    ⟨place.matrix.low, place.left.low, endMat.trans left,
      (place.left.high.trans alloc).trans left, cols, last⟩
  have lin : Input r[204] (leftBase f n) d.matrix d.left B (queries B t w).1 a :=
    ⟨ma, ha.regs.len, ptr, by rw [← matrix_end]; exact ha.regs.matrix, ha.regs.left,
      (WarmTargets.matrix_words ..).mp ha.input.matrix, (WarmTargets.array_words ..).mp ha.left⟩
  obtain ⟨v, lpath, cursor, outL⟩ := side_exact lspace lin (.inl rfl) wl wide cap
  have hv := keep_warm place (alloc.trans left) lpath.frame ha
  have mv := (keep_warm_reg lspace.low lpath.frame 209 (by decide) le_rfl).trans ma
  have rspace : SideSpace H (rightBase f m n) d.matrix d.right m n :=
    ⟨place.matrix.low, place.right.low, endMat.trans (left.trans right),
      (place.right.high.trans alloc).trans (left.trans right), cols, le_rfl⟩
  have rin : Input r[205] (rightBase f m n) d.matrix d.right B (queries B t w).2 v :=
    ⟨mv, hv.regs.len, cursor, by rw [← matrix_end]; exact hv.regs.matrix, hv.regs.right,
      (WarmTargets.matrix_words ..).mp hv.input.matrix, (WarmTargets.array_words ..).mp hv.right⟩
  obtain ⟨u, rpath, stop, outR⟩ := side_exact rspace rin (.inr rfl) wr wide cap
  have tail := (lpath.enlarge (writes_sub le_rfl last)).seq
    (rpath.enlarge (writes_sub right le_rfl))
  have path := (first.enlarge (writes_sub le_rfl (right.trans last))).seq
    (tail.enlarge (writes_sub left le_rfl))
  exact ⟨u, path, keep_warm place alloc path.frame h,
    (keep_warm_reg low path.frame 209 (by decide) le_rfl).trans height, stop,
    keep_row tail.frame low le_rfl bits, outL.keep lspace.low le_rfl rpath.frame, outR⟩

/-- Composable deterministic continuation, with the very same write allowance
at every prefix and at the return. No field width or bound on t is read by this text. -/
theorem warm_clear (place : WarmTargets.Layout W d m n) (alloc : W.hi ≤ f)
    (h : WarmTargets.Result d b B t w s) (matrix : ∀ i j, WarmTargets.Fits b (B i j))
    (height : s 209 = (m : ℤ)) (free : s 213 = (f : ℤ)) :
    Runs (window f m n b) text s (ticks m n) (footprint f m n) (Result d f b B t w) ∧
    PrefixIn text s (ticks m n) (footprint f m n) := by
  obtain ⟨_, path, out⟩ := warm_clear_exact place alloc h matrix height free
  exact ⟨path.runs out, path.writes⟩

#print axioms window
#print axioms warm_clear_exact
#print axioms warm_clear

end CVPRelease.WarmClear
