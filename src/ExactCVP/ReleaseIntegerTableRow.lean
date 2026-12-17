import ExactCVP.ReleaseIntegerTableRAM

/-!
# Fixed row computation from the original signed fields

The caller supplies the precision in 210, and the numerator and positive
denominator of the score, observed minimum and scale in 213 through 218.
The prefix writes only 211 and 212. These become the two words read by
the unchanged Gaussian routine. The row returns the stored integer in 20.
-/

namespace CVPRelease.IntegerTable

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits ratBits_le)
open Suffix (minimum lookup)

/-- The two cross products, their difference, and the three remaining products. -/
def rowOps : Ops :=
  [.mul r[211] r[213] r[216], .mul r[212] r[215] r[214],
   .sub r[211] r[211] r[212], .mul r[211] r[211] r[218],
   .mul r[212] r[214] r[216], .mul r[212] r[212] r[217]]

def rowText : Text := .seq (block rowOps) GaussRAM.text

theorem row_size : (lowered rowText).size = 117 := rfl

theorem row_clean : coinFree (lowered rowText) = true := rfl

/-- Logical write frame for the composed text. -/
def rowWrites : Finset ℕ := {211, 212} ∪ GaussRAM.writes

structure RowInputs (m : Memory) (b : ℕ) (u lo Q : ℚ) : Prop where
  precision : m 210 = (b : ℤ)
  scoreNum : m 213 = u.num
  scoreDen : m 214 = (u.den : ℤ)
  minNum : m 215 = lo.num
  minDen : m 216 = (lo.den : ℤ)
  scaleNum : m 217 = Q.num
  scaleDen : m 218 = (Q.den : ℤ)

variable {W : Window} {m : Memory} {u lo Q : ℚ} {w t b N : ℕ} {v : Fin N → ℚ}

theorem RowInputs.frame {m' : Memory} (a : RowInputs m b u lo Q)
    (fr : SameOutside rowWrites m m') : RowInputs m' b u lo Q :=
  ⟨(fr 210 (by simp [rowWrites])).trans a.precision,
    (fr 213 (by simp [rowWrites])).trans a.scoreNum,
    (fr 214 (by simp [rowWrites])).trans a.scoreDen,
    (fr 215 (by simp [rowWrites])).trans a.minNum,
    (fr 216 (by simp [rowWrites])).trans a.minDen,
    (fr 217 (by simp [rowWrites])).trans a.scaleNum,
    (fr 218 (by simp [rowWrites])).trans a.scaleDen⟩

/-- Magnitudes of all six computed words, including the transient products. -/
theorem row_products (hu : ratBits u ≤ w) (hl : ratBits lo ≤ w) (ht : ratBits Q ≤ t) :
    bits (u.num * (lo.den : ℤ)) ≤ coinWidth w t ∧
    bits (lo.num * (u.den : ℤ)) ≤ coinWidth w t ∧
    bits (gap u lo) ≤ coinWidth w t ∧ bits (exponentNum u lo Q) ≤ coinWidth w t ∧
    bits ((u.den : ℤ) * (lo.den : ℤ)) ≤ coinWidth w t ∧
    bits (exponentDen u lo Q) ≤ coinWidth w t := by
  obtain ⟨h₁, h₂, h₃⟩ := gap_width hu hl
  have hd := AtanLoop.product_bits (x := (u.den : ℤ)) (y := (lo.den : ℤ))
    (ratBits_le.mp hu).2 (ratBits_le.mp hl).2
  unfold coinWidth
  refine ⟨h₁.trans (by omega), h₂.trans (by omega), h₃.trans (by omega), ?_,
    hd.trans (by omega), ?_⟩
  · exact (AtanLoop.product_bits (x := gap u lo) (y := (Q.den : ℤ)) h₃
      (ratBits_le.mp ht).2).trans (by omega)
  · exact (AtanLoop.product_bits hd (y := Q.num) (ratBits_le.mp ht).1).trans (by omega)

/-- No sign or ordering condition is needed for the straight-line prefix. -/
theorem prepare_exact (room : ctl < W.hi) (wide : coinWidth w t ≤ (W.env 0).width)
    (a : RowInputs m b u lo Q) (hu : ratBits u ≤ w) (hl : ratBits lo ≤ w)
    (ht : ratBits Q ≤ t) :
    ExpLoop.Exact W (block rowOps) m 6 {211, 212} (fun n => CoinInputs n b u lo Q) := by
  obtain ⟨l, r, g, _, d, _⟩ := row_products hu hl ht
  have lw := l.trans wide
  have rw' := r.trans wide
  have gw := g.trans wide
  have dw := d.trans wide
  unfold gap at gw
  have sw : w ≤ (W.env 0).width := by unfold coinWidth at wide; omega
  have tw : t ≤ (W.env 0).width := by unfold coinWidth at wide; omega
  have un : bits u.num ≤ (W.env 0).width := (ratBits_le.mp hu).1.trans sw
  have ud : addressBits u.den ≤ (W.env 0).width := (ratBits_le.mp hu).2.trans sw
  have mn : bits lo.num ≤ (W.env 0).width := (ratBits_le.mp hl).1.trans sw
  have md : addressBits lo.den ≤ (W.env 0).width := (ratBits_le.mp hl).2.trans sw
  have qn : bits Q.num ≤ (W.env 0).width := (ratBits_le.mp ht).1.trans tw
  have qd : addressBits Q.den ≤ (W.env 0).width := (ratBits_le.mp ht).2.trans tw
  change 256 < W.hi at room
  apply ExpLoop.Exact.of_block rowOps
  · simp [rowOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, a.scoreNum, a.scoreDen, a.minNum,
      a.minDen, a.scaleNum, a.scaleDen, un, ud, mn, md, qn, qd, lw, rw', gw, dw]
    omega
  · simp [rowOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [CoinInputs, rowOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      a.precision, a.scoreNum, a.scoreDen, a.minNum, a.minDen, a.scaleNum, a.scaleDen]

theorem room_for_products (w t b : ℕ) :
    coinWidth w t ≤ ((GaussRAM.window (coinWidth w t + b)).env 0).width := by
  refine le_trans ?_ ((GaussRAM.argWidth_le _).trans (GaussRAM.window_width _))
  exact le_trans (by omega) (GaussRAM.small_le _)

/-- Count includes every preprocessing instruction and the actual coin path. -/
def rowSteps (b : ℕ) (u lo Q : ℚ) : ℕ :=
  6 + GaussRAM.steps b (exponentNum u lo Q) (exponentDen u lo Q)

theorem rowSteps_le (b : ℕ) (u lo Q : ℚ) : rowSteps b u lo Q ≤ 201*b + 532 := by
  have h := GaussRAM.steps_le b (exponentNum u lo Q) (exponentDen u lo Q)
  unfold GaussRAM.ticks at h
  unfold rowSteps
  omega

section Run

variable (hN : 0 < N) (hQ : 0 < Q) (hv : ∀ i, ratBits (v i) ≤ w)
    (ht : ratBits Q ≤ t) (hb : 0 < b) (i : Fin N)

include hQ hv ht hb

/-- The prefix establishes all assumptions for the physical coin call. -/
theorem row_exact (a : RowInputs m b (v i) (minimum v hN) Q) :
    ExpLoop.Exact (GaussRAM.window (coinWidth w t+b)) rowText m
      (rowSteps b (v i) (minimum v hN) Q) rowWrites
      (fun z => z 20 = (lookup (build v hN Q b) i : ℤ)) := by
  have start := prepare_exact (GaussRAM.window_room _) (room_for_products w t b)
    a (hv i) (minimum_width hN hv) ht
  apply start.seq Finset.subset_union_left Finset.subset_union_right
  intro n _ input
  obtain ⟨hx, hy, bx, by', _⟩ := row_words hN hQ hv ht b i
  obtain ⟨z, path, value, frame, pre⟩ := GaussRAM.exact_run input.gauss hx hy bx by'
  refine ⟨z, path, ?_, frame, pre⟩
  rw [lookup_coin v hN Q b hb]
  exact value.answer

theorem row_runs (a : RowInputs m b (v i) (minimum v hN) Q) :
    Runs (GaussRAM.window (coinWidth w t+b)) rowText m (201*b + 532) rowWrites
      (fun z => z 20 = (lookup (build v hN Q b) i : ℤ)) :=
  (row_exact hN hQ hv ht hb i a).runs.mono (Finset.Subset.refl _) (rowSteps_le ..)
    (fun _ _ h => h)

theorem row_placed {s : State} (live : s.halted = false)
    (a : RowInputs s.mem b (v i) (minimum v hN) Q) :
    AtanLoop.PlacedRun (GaussRAM.window (coinWidth w t+b)) rowText s (201*b + 532) rowWrites
      (fun z => z 20 = (lookup (build v hN Q b) i : ℤ)) :=
  AtanLoop.placed_of_runs live (row_runs hN hQ hv ht hb i a)

end Run

#print axioms rowOps
#print axioms rowText
#print axioms rowSteps
#print axioms row_size
#print axioms row_clean
#print axioms rowWrites
#print axioms RowInputs
#print axioms RowInputs.frame
#print axioms room_for_products
#print axioms rowSteps_le
#print axioms row_products
#print axioms prepare_exact
#print axioms row_exact
#print axioms row_runs
#print axioms row_placed

end CVPRelease.IntegerTable
