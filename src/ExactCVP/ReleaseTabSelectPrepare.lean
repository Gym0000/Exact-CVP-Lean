import ExactCVP.ReleaseTabSelectBlocks

/-! Register and table handoff. The score count comes from 22 while the
counter that computes the power exponent starts from the original 211. -/

namespace CVPRelease.TabSelect

open LinftySVP.Algorithm (Memory Program State run addressBits bits bits_mul_bound)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable TableAt RowAt)
open TableRows (distinct select score margin)

variable {p n : ℕ}

structure Routed (B : Buffers) (c : Scalars) (X : IntTable p n) (y : Fin p → ℤ)
    (xs : List (Coeff n)) (s : Memory) : Prop where
  input : ScoreRAM.TableInput B.matrix B.target B.rows.dest B.scores X y (distinct xs).get s
  extra : Extra B c p s
  len : s 200 = (xs.length.size : ℤ)
  ids : s 217 = (B.ids : ℤ)
  out : s 218 = (B.out : ℤ)

variable {W : Window} {B : Buffers} {c : Scalars} {w : ℕ}
  {s v : Memory} {X : IntTable p n} {y : Fin p → ℤ} {xs : List (Coeff n)}

theorem prepare_low {a : ℕ} (ha : a ∈ prepareWrites) : a ≤ 218 ∨ a = 256 := by
  simp only [prepareWrites, countWrites, Setup.loopWrites, routeWrites, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton] at ha
  omega

theorem prepare_run (l : Layout W B p n xs.length) (h : Resident B c X y xs s)
    (wide : width p n xs.length w ≤ W.width) :
    Runs W prepare s (prepareTicks xs.length) prepareWrites (Routed B c X y xs) := by
  have hi := l.scoring.room
  have small : 2 ≤ (W.env 0).width := address_word (i := 2) (by omega)
  have len : xs.length.size ≤ (W.env 0).width :=
    address_word ((Nat.le_add_left ..).trans l.idsEnd)
  rw [prepareTicks, digits_eq]
  apply (count_run l h.header (distinct_le xs) wide).seq
  rintro m fr ⟨one, count, raw, stride, dense⟩
  apply (Setup.size_run hi small len raw).seq
  intro a pre exponent
  have ex : Extra B c p a := h.header.extra.keep fun i lo up =>
    (pre _ (by simp only [Setup.loopWrites, Finset.mem_insert, Finset.mem_singleton]; omega)).trans
      (fr _ (by simp only [countWrites, Finset.mem_insert, Finset.mem_singleton]; omega))
  apply (route_run l ex ((pre _ (by decide)).trans one) exponent).result
  rintro b last ⟨size, rows, matrix, target, scores, ids, out⟩
  have frame : SameOutside prepareWrites s b := fr.union_trans (pre.union_trans last)
  have high (i : ℕ) (lo : 258 ≤ i) : b i = s i :=
    frame _ (fun mem => by have := prepare_low mem; omega)
  have keep := pre.union_trans last
  refine ⟨⟨⟨⟨rows, (keep _ (by decide)).trans stride, matrix, target,
    (keep _ (by decide)).trans dense⟩, (keep _ (by decide)).trans count, scores⟩,
    ?_, ?_, ?_⟩, h.header.extra.keep fun i lo up =>
      frame _ (fun mem => by have := prepare_low mem; omega), size, ids, out⟩
  · intro i j
    have := l.scoring.xHigh
    exact (high _ (by omega)).trans (h.matrix i j)
  · intro i
    have := l.scoring.vHigh
    exact (high _ (by omega)).trans (h.target i)
  · intro i j
    have := l.scoring.zHigh
    exact (high _ (by omega)).trans (h.rows i j)

/-- State at the end of the scoring loop. Its read-only registers carry
both the live count and the measured binary length of the raw count. -/
structure Scored (B : Buffers) (c : Scalars) (X : IntTable p n) (y : Fin p → ℤ)
    (xs : List (Coeff n)) (s : Memory) : Prop extends Routed B c X y xs s where
  values : RowAt s B.scores (ScoreRAM.scores X y (distinct xs).get)

theorem score_run (l : Layout W B p n xs.length) (h : Routed B c X y xs s)
    (fit : Bounds c X y xs w) (wide : width p n xs.length w ≤ W.width) :
    Runs W ScoreRAM.tableText s (ScoreRAM.tableTicks (distinct xs).length p n)
      (ScoreRAM.tableWrites B.scores (distinct xs).length) (Scored B c X y xs) := by
  apply (ScoreRAM.table_run (l.score (distinct_le xs)) h.input fit.matrix fit.target fit.kept
    (score_wide wide)).result
  intro z fr done
  have hi := l.scoring.outHigh
  have keep (i : ℕ) (lo : 230 ≤ i) (up : i ≤ 239) : z i = s i :=
    fr _ (by rw [ScoreRAM.mem_tableWrites]; omega)
  exact ⟨⟨done.input, h.extra.keep keep, (fr _ (by rw [ScoreRAM.mem_tableWrites]; omega)).trans h.len,
    (fr _ (by rw [ScoreRAM.mem_tableWrites]; omega)).trans h.ids,
    (fr _ (by rw [ScoreRAM.mem_tableWrites]; omega)).trans h.out⟩, done.values⟩

/-- Install the original scale and cubic tolerance without disturbing any
score, any dense coefficient, or the row count. -/
theorem install_run (l : Layout W B p n xs.length) (h : Scored B c X y xs s)
    (fit : Bounds c X y xs w) (wide : width p n xs.length w ≤ W.width) :
    Runs W (block marginOps) s 7 marginWrites (fun z =>
      TrimRAM.Input (params B c xs.length) (ScoreRAM.scores X y (distinct xs).get) z ∧
      TrimRAM.Rows B.rows.dest B.out (distinct xs).get z) := by
  apply (margin_run l.scoring.room h.extra fit wide).result
  rintro z fr ⟨zero, scale, cubic, denom⟩
  have a := h.input.args
  have keep (i : ℕ) (lo : 210 ≤ i) : z i = s i :=
    fr _ (by simp only [marginWrites, Finset.mem_insert, Finset.mem_singleton]; omega)
  refine ⟨⟨⟨(keep _ (by decide)).trans a.count, (keep _ (by decide)).trans a.dest, ?_⟩,
    (fr _ (by decide)).trans (by rw [params_a]; exact h.len), zero, scale, cubic, denom,
    (keep _ (by decide)).trans h.ids⟩,
    (keep _ (by decide)).trans a.cols, (keep _ (by decide)).trans a.coeff,
    (keep _ (by decide)).trans h.out, ?_⟩
  · intro i
    have := l.scoring.outHigh
    exact (keep (B.scores+i.val) (by omega)).trans (h.values i)
  · intro i j
    have := l.scoring.zHigh
    exact (keep _ (by omega)).trans (h.input.zs i j)

#print axioms prepare_run
#print axioms score_run
#print axioms install_run

end CVPRelease.TabSelect
