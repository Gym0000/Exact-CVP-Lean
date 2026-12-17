import ExactCVP.ReleaseAttemptBounds

/-!
# The two straight-line blocks before the Gaussian call

The shared denominator of the squared distances is formed only once.
No rational arithmetic instruction or normalization is needed.
-/

namespace CVPRelease.Attempt

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI
open ScalarBounds (ratBits ratBits_le nearest nearest_eq signedBits_eq
  squareNum squareDen offsetNum gapNum exponentNum exponentDen CandidateBounds)
open ExpLoop (Exact)

structure Squares (c : ℚ) (k : ℤ) (m : Memory) : Prop where
  value : m 243 = k
  proposal : m 211 = squareNum c k
  modal : m 212 = squareNum c (nearest c)

/-- All three input registers and the saved value at the call site. -/
structure Ready (q c : ℚ) (p : ℕ) (k : ℤ) (m : Memory) : Prop where
  value : m 243 = k
  inputs : GaussRAM.Inputs m (h p) (exponentNum q c k) (exponentDen q c)

variable {W : Window} {m : Memory} {q c : ℚ} {w p i u : ℕ} {k : ℤ}

theorem squares_exact (room : ctl < W.hi) (wide : width (w+p) ≤ (W.env 0).width)
    (a : Header m q c p) (r : Words m i u) (hc : ratBits c ≤ w)
    (g : GateBits q c p i (W.env 0).width)
    (bnd : CandidateBounds q c w p (candidate q c p i)) :
    Exact W (block squareOps) m 7 writes (Squares c (candidate q c p i)) := by
  have small := (small_le _).trans wide
  have dn : addressBits c.den ≤ (W.env 0).width := (ratBits_le.mp hc).2.trans (by omega)
  have nm : bits c.num ≤ (W.env 0).width := (ratBits_le.mp hc).1.trans (by omega)
  have sz := bnd.signed
  have md := bnd.modeSigned
  rw [signedBits_eq] at sz md
  have bk : bits (lo q c p + (i : ℤ)) ≤ (W.env 0).width :=
    (Nat.le_succ _).trans (sz.trans (by omega))
  have bm : bits (nearest c) ≤ (W.env 0).width := by
    rw [nearest_eq]
    exact (Nat.le_succ _).trans (md.trans (by omega))
  have pk : bits ((lo q c p + (i : ℤ)) * c.den) ≤ (W.env 0).width :=
    bnd.product.trans (by omega)
  have pm : bits (nearest c * c.den) ≤ (W.env 0).width := by
    rw [nearest_eq]
    exact bnd.modeProduct.trans (by omega)
  have ok : bits ((lo q c p + (i : ℤ)) * c.den - c.num) ≤ (W.env 0).width :=
    bnd.offset.num.trans (by omega)
  have om : bits (nearest c * c.den - c.num) ≤ (W.env 0).width := by
    rw [nearest_eq]
    exact bnd.modeOffset.num.trans (by omega)
  change 256 < W.hi at room
  apply Exact.of_block squareOps
  · simp [squareOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, a.lower, r.index, a.cnum, a.cden, a.mode,
      g.lower, g.index, dn, nm, bk, bm, pk, pm, ok, om]
    omega
  · simp [squareOps, writesIn, Named.Op.lower, Op.writeAddress]
  · constructor <;> simp [squareOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      a.lower, r.index, a.cnum, a.cden, a.mode, squareNum, offsetNum, candidate]

private theorem ratio_block {j : ℕ} (room : ctl < W.hi) (wide : width (w+p) ≤ (W.env 0).width)
    (qn : m 220 = q.num) (qd : m 221 = q.den) (cd : m 223 = c.den)
    (prec : m 234 = j) (dh : addressBits j ≤ (W.env 0).width)
    (hw : ratBits q ≤ w) (hc : ratBits c ≤ w)
    (sq : Squares c k m) (bnd : CandidateBounds q c w p k) :
    Exact W (block ratioOps) m 6 writes (fun n =>
      n 243 = k ∧ GaussRAM.Inputs n j (exponentNum q c k) (exponentDen q c)) := by
  have small := (small_le _).trans wide
  have dc : addressBits c.den ≤ (W.env 0).width := (ratBits_le.mp hc).2.trans (by omega)
  have dq : addressBits q.den ≤ (W.env 0).width := (ratBits_le.mp hw).2.trans (by omega)
  have nq : bits q.num ≤ (W.env 0).width := (ratBits_le.mp hw).1.trans (by omega)
  have sk : bits (squareNum c k) ≤ (W.env 0).width := bnd.square.num.trans (by omega)
  have sm : bits (squareNum c (nearest c)) ≤ (W.env 0).width := by
    rw [nearest_eq]
    exact bnd.modeSquare.num.trans (by omega)
  have diff : bits (squareNum c k - squareNum c (nearest c)) ≤ (W.env 0).width :=
    bnd.gap.num.trans (by omega)
  have den : bits ((c.den : ℤ) * c.den) ≤ (W.env 0).width := bnd.square.den.trans (by omega)
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  change 256 < W.hi at room
  apply Exact.of_block ratioOps
  · simp [ratioOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, qn, qd, cd, prec,
      sq.proposal, sq.modal, sk, sm, diff, den, dq, nq, dc, dh, zero]
    omega
  · simp [ratioOps, writesIn, Named.Op.lower, Op.writeAddress]
  · refine ⟨?_, ⟨?_, ?_, ?_⟩⟩
    all_goals simp [ratioOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      sq.value, sq.proposal, sq.modal, qn, qd, cd, prec, exponentNum,
      exponentDen, gapNum, squareDen]

theorem ratio_exact (room : ctl < W.hi) (wide : width (w+p) ≤ (W.env 0).width)
    (a : Header m q c p) (hp : 1 ≤ p) (hw : ratBits q ≤ w) (hc : ratBits c ≤ w)
    (sq : Squares c k m) (bnd : CandidateBounds q c w p k) :
    Exact W (block ratioOps) m 6 writes (Ready q c p k) := by
  have small := (small_le _).trans wide
  have dh : addressBits (h p) ≤ (W.env 0).width :=
    (ScalarBounds.coinBits_size hp).trans (by omega)
  obtain ⟨n, path, ⟨val, input⟩, fr, pre⟩ :=
    ratio_block room wide a.qnum a.qden a.cden a.coinBits dh hw hc sq bnd
  exact ⟨n, path, ⟨val, input⟩, fr, pre⟩

theorem prepare_exact (room : ctl < W.hi) (wide : width (w+p) ≤ (W.env 0).width)
    (a : Header m q c p) (r : Words m i u) (hp : 1 ≤ p)
    (hw : ratBits q ≤ w) (hc : ratBits c ≤ w)
    (g : GateBits q c p i (W.env 0).width)
    (bnd : CandidateBounds q c w p (candidate q c p i)) :
    Exact W prepareText m 13 writes (Ready q c p (candidate q c p i)) := by
  apply (squares_exact room wide a r hc g bnd).seq (j := 6) (Finset.Subset.refl _)
    (Finset.Subset.refl _)
  exact fun _ fr sq => ratio_exact room wide (header_frame a fr) hp hw hc sq bnd

end CVPRelease.Attempt
