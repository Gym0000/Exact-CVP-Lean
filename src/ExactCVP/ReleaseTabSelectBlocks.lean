import ExactCVP.ReleaseTabSelectCode

/-! The three register blocks, including all their operand charges. -/

namespace CVPRelease.TabSelect

open LinftySVP.Algorithm (Memory Program State run addressBits bits bits_mul_bound)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable TableAt RowAt)
open TableRows (distinct select score margin)
open LinftySVP.Algorithm.Structured (Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)

variable {W : Window} {B : Buffers} {c : Scalars} {p n u w k : ℕ}
  {s v : Memory} {X : IntTable p n} {y : Fin p → ℤ} {xs : List (Coeff n)}
  {A : Basis p n} {t : Fin p → ℚ} {qSq : ℚ}

theorem count_run (l : Layout W B p n u) (h : Header B c p n u k s)
    (hk : k ≤ u) (wide : width p n u w ≤ W.width) :
    Runs W (block countOps) s 5 countWrites (fun v =>
      v 23 = 1 ∧ v 215 = (k : ℤ) ∧ v 20 = (u : ℤ) ∧ v 211 = (n : ℤ) ∧
      v 214 = (B.rows.dest : ℤ)) := by
  have hi := l.scoring.room
  have hu : u ≤ W.hi := (Nat.le_add_left ..).trans l.idsEnd
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wu : addressBits u ≤ (W.env 0).width := address_word hu
  have wk : addressBits k ≤ (W.env 0).width := address_word (hk.trans hu)
  have wn : addressBits n ≤ (W.env 0).width := by
    change n.size ≤ _
    rw [width_eq] at wide
    simp only [Window.env]
    omega
  have wd : addressBits B.rows.dest ≤ (W.env 0).width := address_word ((Nat.le_add_right ..).trans l.scoring.zEnd)
  apply Runs.block
  · simp [countOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, h.raw, h.stride, h.count, h.dense,
      wu, wk, wn, wd]
    omega
  · simp [countOps, countWrites, writesIn, lower, Op.writeAddress]
  · simp [countOps, evalBlock, lower, Op.eval, Finsupp.update_apply,
      h.raw, h.stride, h.count, h.dense]

theorem route_run (l : Layout W B p n u) (h : Extra B c p s)
    (unit : s 23 = 1) (len : s 21 = (u.size : ℤ)) :
    Runs W (block routeOps) s 7 routeWrites (fun v =>
      v 200 = (u.size : ℤ) ∧ v 210 = (p : ℤ) ∧ v 212 = (B.matrix : ℤ) ∧
      v 213 = (B.target : ℤ) ∧ v 216 = (B.scores : ℤ) ∧ v 217 = (B.ids : ℤ) ∧
      v 218 = (B.out : ℤ)) := by
  have hi := l.scoring.room
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wu : addressBits u.size ≤ (W.env 0).width := address_word ((Setup.size_self u).trans ((Nat.le_add_left ..).trans l.idsEnd))
  have wp : addressBits p ≤ (W.env 0).width := address_word ((Nat.le_add_left ..).trans l.scoring.vEnd)
  have wx : addressBits B.matrix ≤ (W.env 0).width := address_word ((Nat.le_add_right ..).trans l.scoring.xEnd)
  have wy : addressBits B.target ≤ (W.env 0).width := address_word ((Nat.le_add_right ..).trans l.scoring.vEnd)
  have ws : addressBits B.scores ≤ (W.env 0).width := address_word ((Nat.le_add_right ..).trans l.scoring.outEnd)
  have wi : addressBits B.ids ≤ (W.env 0).width := address_word ((Nat.le_add_right ..).trans l.idsEnd)
  have wo : addressBits B.out ≤ (W.env 0).width := address_word ((Nat.le_add_right ..).trans l.outEnd)
  apply Runs.block
  · simp [routeOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, unit, len, h.ambient, h.matrix,
      h.target, h.scores, h.ids, h.output, wu, wp, wx, wy, ws, wi, wo]
    omega
  · simp [routeOps, routeWrites, writesIn, lower, Op.writeAddress]
  · simp [routeOps, evalBlock, lower, Op.eval, Finsupp.update_apply, unit, len,
      h.ambient, h.matrix, h.target, h.scores, h.ids, h.output]

theorem margin_run (hi : 256 < W.hi) (h : Extra B c p s) (fit : Bounds c X y xs w)
    (wide : width p n xs.length w ≤ W.width) :
    Runs W (block marginOps) s 7 marginWrites (fun v =>
      v 201 = 0 ∧ v 202 = c.e ∧ v 203 = c.cubic ∧ v 204 = c.q) := by
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have rank : addressBits c.n₀ ≤ w := fit.rank
  obtain ⟨two, three, _⟩ := fit.products
  have := fit.scale
  have := fit.numerator
  have := fit.denominator
  have room : 4*w ≤ (W.env 0).width := by
    rw [width_eq, payload] at wide
    simp only [Window.env]
    omega
  apply Runs.block
  · simp [marginOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, h.rank, h.scale, h.numerator,
      h.denominator]
    omega
  · simp [marginOps, marginWrites, writesIn, lower, Op.writeAddress]
  · simp [marginOps, evalBlock, lower, Op.eval, Finsupp.update_apply, h.rank,
      h.scale, h.numerator, h.denominator, Scalars.cubic]

#print axioms count_run
#print axioms route_run
#print axioms margin_run

end CVPRelease.TabSelect
