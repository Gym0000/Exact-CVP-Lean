import ExactCVP.ReleaseWeighAllFraction

/-!
# Feeding original, possibly unreduced, fields to the unchanged row code
-/

namespace CVPRelease.WeighAll

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits ratBits_le)
open IntegerTable (build rowText rowWrites RowInputs coinWidth)
open Suffix (minimum lookup)

open IntegerTable (rowOps)

structure Fields (m : Memory) (b : ℕ) (u lo Q : Fraction) : Prop where
  precision : m 210 = (b : ℤ)
  scoreNum : m 213 = u.num
  scoreDen : m 214 = (u.den : ℤ)
  minNum : m 215 = lo.num
  minDen : m 216 = (lo.den : ℤ)
  scaleNum : m 217 = Q.num
  scaleDen : m 218 = (Q.den : ℤ)

variable {W : Window} {m : Memory} {u lo Q : Fraction} {w t b N : ℕ}

theorem prepare (room : ctl < W.hi) (wide : coinWidth w t ≤ (W.env 0).width)
    (a : Fields m b u lo Q) (hu : fieldBits u ≤ w) (hl : fieldBits lo ≤ w)
    (ht : fieldBits Q ≤ t) :
    ExpLoop.Exact W (block rowOps) m 6 {211, 212}
      (fun n => GaussRAM.Inputs n b (rowNum u lo Q) (rowDen u lo Q)) := by
  obtain ⟨l, r, g⟩ := cross_width hu hl
  have d := AtanLoop.product_bits (x := (u.den : ℤ)) (y := (lo.den : ℤ))
    (fieldBits_le.mp hu).2 (fieldBits_le.mp hl).2
  unfold coinWidth at wide
  have lw := l.trans (by omega : 2*w ≤ (W.env 0).width)
  have rw' := r.trans (by omega : 2*w ≤ (W.env 0).width)
  have gw := g.trans (by omega : 2*w+1 ≤ (W.env 0).width)
  have dw := d.trans (by omega : w+w ≤ (W.env 0).width)
  unfold cross at gw
  have sw : w ≤ (W.env 0).width := by omega
  have tw : t ≤ (W.env 0).width := by omega
  have un : bits u.num ≤ (W.env 0).width := (fieldBits_le.mp hu).1.trans sw
  have ud : addressBits u.den ≤ (W.env 0).width := (fieldBits_le.mp hu).2.trans sw
  have mn : bits lo.num ≤ (W.env 0).width := (fieldBits_le.mp hl).1.trans sw
  have md : addressBits lo.den ≤ (W.env 0).width := (fieldBits_le.mp hl).2.trans sw
  have qn : bits Q.num ≤ (W.env 0).width := (fieldBits_le.mp ht).1.trans tw
  have qd : addressBits Q.den ≤ (W.env 0).width := (fieldBits_le.mp ht).2.trans tw
  change 256 < W.hi at room
  apply ExpLoop.Exact.of_block rowOps
  · simp [rowOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, a.scoreNum, a.scoreDen, a.minNum,
      a.minDen, a.scaleNum, a.scaleDen, un, ud, mn, md, qn, qd, lw, rw', gw, dw]
    omega
  · simp [rowOps, writesIn, Named.Op.lower, Op.writeAddress]
  · constructor <;>
      simp [rowNum, cross, rowDen, rowOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
        a.precision, a.scoreNum, a.scoreDen, a.minNum, a.minDen, a.scaleNum, a.scaleDen]

/-- All factors remain in the machine computation. Only the logical result
is identified with the normalized rational table. -/
theorem raw_row_exact {v : Fin N → Fraction} (room : ctl < W.hi)
    (wide : width w t b ≤ (W.env 0).width) (hN : 0 < N) (hQ : 0 < Q.value)
    (i : Fin N) (hi : fieldBits (v i) ≤ w) (hl : fieldBits lo ≤ w)
    (ht : fieldBits Q ≤ t) (hb : 0 < b) (eq : lo.value = minimum (values v) hN)
    (a : Fields m b (v i) lo Q) :
    ExpLoop.Exact W rowText m
      (6 + GaussRAM.steps b (rowNum (v i) lo Q) (rowDen (v i) lo Q)) rowWrites
      (fun z => z 20 = (lookup (build (values v) hN Q.value b) i : ℤ)) := by
  have first := prepare room (width_products wide) a hi hl ht
  apply first.seq Finset.subset_union_left Finset.subset_union_right
  intro n _ input
  have le : lo.value ≤ (v i).value := by
    rw [eq]
    exact (Suffix.minimum_spec (values v) hN).1 i
  have hx : 0 ≤ rowNum (v i) lo Q :=
    mul_nonneg ((cross_nonneg ..).mpr le) (Int.natCast_nonneg _)
  obtain ⟨bx, by'⟩ := row_bounds hi hl ht
  obtain ⟨z, path, result, frame, pre⟩ :=
    GaussRAM.exact_of_width room wide input hx (rowDen_pos _ _ hQ) bx by'
  refine ⟨z, path, ?_, frame, pre⟩
  dsimp only
  rw [result.answer, row_coin b hQ le, eq, IntegerTable.lookup_coin _ hN _ b hb]
  rfl

#print axioms prepare
#print axioms raw_row_exact

end CVPRelease.WeighAll
