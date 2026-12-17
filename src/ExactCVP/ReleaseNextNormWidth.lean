import ExactCVP.ReleaseNextNormPlaced

/-!
# Widths from the mathematical spine and from the original resident data

Only the reduced variance crosses an edge. The initial width can be taken
directly from mathematical bounds, or obtained from diagonal, predecessor,
scale and variance words without imposing a bound on unrelated cache data.
-/

namespace CVPRelease.NextNorm

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction pivots)
open WindowStep (cut Input Room window allowance)
open WarmTargets (PairAt)
open ExpLoop (Exact)
open FasterSVP.GDD26.Lib.Binary (gcdIterations gcdIterations_le_size)

open WindowStep (inputBits)
open Spine (Fits growth)
open CVP.Parameters (ell)
open LinftySVP.Random (bits_mul_le)
open LinftySVP.Implementation.FractionNormalize (canonical_width)

variable {m n h a H L : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window} {xs : Fin (n-h) → ℚ} {entry z : State} {P : Program}

variable {b i : ℕ} {q : ℚ}

/-- The canonical pair for an entry of the spine. -/
def pack (q : ℚ) : Fraction := ⟨q.num, q.den⟩

/-- Readout, used in proofs about a proper cut only. -/
def readPair (v : Memory) : Fraction := ⟨v 56, v 57⟩

def payloadBits (n b : ℕ) := b + n * growth n
def candidateBits (n b : ℕ) := b + (n+1) * growth n

/-- The maximum resident width also covers the untouched unreduced
diagonal, predecessor and scale words. -/
def entryBits (C : Cache n) (b : ℕ) :=
  max (AdjCheck.cacheBits C) (max (bits C.denominator) (payloadBits n b))

theorem payloadBits_eq (n b : ℕ) :
    payloadBits n b = b + n * (24 * ell n ^ 4 + 4 * ell n + 4) := by
  rw [payloadBits, Spine.growth_eq]

theorem fits_iff : Fits b q ↔ bits q.num ≤ b ∧ bits (q.den : ℤ) ≤ b := by
  refine ⟨fun h => h.size, fun h => ?_⟩
  exact ⟨Nat.size_le.mp h.1, Nat.size_le.mp h.2⟩

theorem pair_eq (pair : PairAt v 56 q) : readPair v = pack q := by
  have hd : v 57 = (q.den : ℤ) := pair.den
  rw [readPair, pair.num, hd]
  rfl

theorem pair_fits (pair : PairAt v 56 q) (fit : Fits b q) :
    bits (v 56) ≤ b ∧ bits (v 57) ≤ b := by
  rw [pair.num, show v 57 = (q.den : ℤ) from pair.den]
  exact fits_iff.mp fit

theorem input_bound (C : Cache n) (fit : Fits (payloadBits n b) q) :
    inputBits C (pack q) ≤ entryBits C b := by
  have := fits_iff.mp fit
  unfold inputBits pack entryBits
  dsimp only
  omega

theorem read_bound (C : Cache n) (pair : PairAt v 56 q) (fit : Fits (payloadBits n b) q) :
    inputBits C (readPair v) ≤ entryBits C b := by
  rw [pair_eq pair]
  exact input_bound C fit

theorem payload_growth (hn : 0 < n) (b : ℕ) : growth n ≤ payloadBits n b := by
  exact (Nat.le_mul_of_pos_left _ hn).trans (Nat.le_add_left ..)

/-- All fields of the winning record fit in one variance increment,
including the saved power for arbitrary winning index. -/
theorem record_sizes (hn : 0 < n) (xs : Fin (n-h) → ℚ) (s : ℚ) :
    let i := Pick.choose xs s n
    i.size ≤ growth n ∧ (cut xs s n).size ≤ growth n ∧
    (Pick.upperCut xs s n i).val.size ≤ growth n ∧
    (Pick.gap xs s n i).size ≤ growth n ∧
    (PickScan.power n i).size ≤ growth n ∧ n.size ≤ growth n := by
  intro i
  have hi : i ≤ Pick.count n := (Pick.choose_min xs s hn).2.1
  have count := (Nat.size_le_size hi).trans (PickLoop.count_size n)
  have pow := Nat.mul_le_mul_left (ell n) (Nat.mul_le_mul_left 24 hi)
  have nsize : n.size ≤ ell n := by
    apply Nat.size_le.mpr
    rw [← Pick.N_eq]
    exact lt_of_lt_of_le (by omega : n < 2*n) (Pick.two_mul_le_N n)
  have rank : n.size ≤ growth n := by
    rw [Spine.growth_eq]
    omega
  have len := (Nat.size_le_size (Nat.sub_le n h)).trans rank
  refine ⟨?_, (Nat.size_le_size (WindowStep.cut_le ..)).trans len,
    (Nat.size_le_size (Nat.le_of_lt_succ (Fin.isLt _))).trans len,
    (Nat.size_le_size (PickLoop.gap_bound xs s n i)).trans len, ?_, rank⟩
  · rw [Spine.growth_eq]
    omega
  · rw [PickScan.power_bits, growth, Nat.mul_add]
    omega

/-- Both old input signs are permitted. The positive replacement is only
used to prove a bound on the canonical mathematical input. -/
theorem seed_variance (C : Cache n) (hs : 0 < s) (val : (p.num : ℚ) / p.den = s) :
    Fits (3*inputBits C p) s := by
  have raw : bits p.num ≤ inputBits C p ∧ bits p.den ≤ inputBits C p := by
    unfold inputBits
    omega
  have repr := (WindowStep.positivePair_spec hs val).1
  rw [← repr.exactValue, fits_iff]
  apply canonical_width _ _ repr.den
  · exact (bits_mul_le p.num p.den).trans (by omega)
  · exact (bits_mul_le p.den p.den).trans (by omega)

/-- The bound accounts for both copies of D in the unscaled denominator.
It is uniform over every original Gram–Schmidt index. -/
theorem seed_lengths (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (p : Fraction) (j : Fin n) :
    Fits (3*inputBits (cache D X y) p) (gsLengthSq A j) := by
  let C := cache D X y
  let F := inputBits C p
  have hf : AdjCheck.cacheBits C ≤ F ∧ bits C.denominator ≤ F := by
    unfold F inputBits
    omega
  have ws := AdjCheck.cacheBits_le.mp hf.1
  have scale : bits D ≤ F := hf.2
  have bn : bits (C.entries j j) ≤ F := ws.diagonal j
  have bd : bits (C.before j) ≤ F := ws.before j
  obtain ⟨pos, _, value⟩ := AdjCheck.ratio rep full j
  have den : 0 < C.before j * D * D := mul_pos (mul_pos pos rep.pos) rep.pos
  have eq : gsLengthSq A j = (C.entries j j : ℚ) / ((C.before j * D * D : ℤ) : ℚ) := by
    rw [value, Int.cast_mul, Int.cast_mul, mul_assoc, ← pow_two]
  rw [eq, fits_iff]
  apply canonical_width _ _ den _ (bn.trans (by change F ≤ 3*F; omega))
  have := bits_mul_le (C.before j) D
  exact (bits_mul_le (C.before j * D) D).trans (by change _ ≤ 3*F; omega)

theorem entryBits_seed (C : Cache n) (p : Fraction) :
    entryBits C (3*inputBits C p) = 3*inputBits C p + n*growth n := by
  unfold entryBits payloadBits inputBits
  omega

/-- Equality of both canonical fields transfers the spine estimate
directly to the actual register widths. -/
theorem Output.payload_width (out : Output a h C p xs s u v)
    (ht : cut xs s n < n-h) (fit : Fits b (nextValue xs s ht)) :
    readPair v = pack (nextValue xs s ht) ∧ bits (v 56) ≤ b ∧ bits (v 57) ≤ b :=
  ⟨pair_eq (out.pair ht), pair_fits (out.pair ht) fit⟩

#print axioms pack
#print axioms readPair
#print axioms payloadBits
#print axioms fits_iff
#print axioms record_sizes
#print axioms seed_variance
#print axioms seed_lengths
#print axioms entryBits_seed
#print axioms Output.payload_width

end CVPRelease.NextNorm
