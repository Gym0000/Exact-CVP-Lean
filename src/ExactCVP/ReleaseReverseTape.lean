import ExactCVP.ReleaseScalar
import ExactCVP.ReleaseScalarBounds
import GDD.Sampling.Reverse

/-!
# Finite tapes for reverse draws

Coordinates own consecutive chunks in increasing index order. The recursive
reader starts at the last chunk. At each call the undrawn coordinates are
zero and the suffix is the one produced on this very tape.
-/

namespace CVPRelease.Reverse

open GDD.Sampling
open Scalar (Tape)
open ScalarBounds (tapeBound ratBits)

abbrev State (d : ℕ) := Fin d → ℤ

/-- Total number of bits, including any unused padding in each chunk. -/
def tapeBits (d w p : ℕ) : ℕ := d * tapeBound w p

/-- The requested prefix, extended by zero on undersized inputs. The length
bound below ensures that this extension is never used on valid inputs. -/
def takeBits (m : ℕ) {n : ℕ} (x : Tape n) : Tape m :=
  fun j => if h : j.val < n then x ⟨j.val, h⟩ else false

-- Reduce the two recursive calls directly so that the proof stored in the
-- executable rational does not need the quotient axiom from Nat.gcd_one_left.
private theorem one_coprime (n : ℕ) : Nat.Coprime 1 n := by
  change Nat.gcd 1 n = 1
  delta Nat.gcd
  change (if h : n % 1 = 0 then (1 : ℕ) else False.elim (h (Nat.mod_one n))) = 1
  rw [dite_eq_left (Nat.mod_one n)]

/-- The dyadic tolerance stored directly as the reduced fraction `1 / 2 ^ p`. -/
def delta (p : ℕ) : ℚ :=
  ⟨1, Nat.pow 2 p, Nat.ne_of_gt (Nat.two_pow_pos p), one_coprime _⟩

theorem delta_eq (p : ℕ) : delta p = 1 / 2 ^ p := by
  rw [one_div]
  apply Rat.ext
  all_goals simp only [delta, Rat.num_inv, Rat.den_inv, Rat.num_pow, Rat.den_pow]
  all_goals norm_num [Int.sign_eq_one_of_pos, show (0 : ℤ) < 2 ^ p by positivity,
    show (2 : ℤ) ^ p ≠ 0 by positivity, Int.natAbs_pow]

/-- Number of bits requested when the current center has been computed. -/
def needed (p : ℕ) (q c : ℚ) : ℕ := Scalar.tapeBits (.shifted c) q (delta p)

/-- Supply the scalar program with just its own prefix. -/
def draw (p : ℕ) (q c : ℚ) {b : ℕ} (x : Tape b) : ℤ :=
  Scalar.program (.shifted c) q (delta p) (takeBits (needed p q c) x)

/-- Recursion on the number of positions left. The last draw is shared by
the continuation kernel and the returned vector. -/
def loop {b : ℕ} : (d : ℕ) → (Fin d → State d → Tape b → ℤ) →
    (Fin d → Tape b) → State d
  | 0, _, _ => fun i => Fin.elim0 i
  | d + 1, f, x =>
    let a := f (Fin.last d) (fun _ => 0) (x (Fin.last d))
    let z := loop d (fun i v => f i.castSucc (Fin.snoc v a)) (fun i => x i.castSucc)
    Fin.snoc z a

/-- A single flat tape. Position i owns the chunk starting at i * tapeBound w p. -/
def program {d : ℕ} (w p : ℕ) (q : Fin d → ℚ) (c : Fin d → State d → ℚ)
    (x : Tape (tapeBits d w p)) : State d :=
  loop d (fun i z => draw p (q i) (c i z)) (Scalar.chunk (w := tapeBound w p) (n := d) x)

/-- The computable scalar prefix length agrees with the integer-only budget. -/
theorem needed_eq {q : ℚ} (hq : 0 < q) (p : ℕ) (a : ℚ) :
    needed p q a = ScalarBounds.tapeBits q a p := by
  rw [needed, delta_eq, Scalar.tapeBits_eq, ScalarBounds.tapeBits_eq hq]

/-- The reservation works for every rational center, including those reached
after an arbitrary sequence of earlier calls. -/
theorem needed_le {w p : ℕ} {q : ℚ} (hq : 0 < q) (hw : ratBits q ≤ w)
    (hp : 1 ≤ p) (c : ℚ) : needed p q c ≤ tapeBound w p := by
  rw [needed_eq hq]
  exact ScalarBounds.tapeBits_le c hq hw hp

theorem takeBits_apply {m n : ℕ} (h : m ≤ n) (x : Tape n) (j : Fin m) :
    takeBits m x j = x (j.castLE h) := by
  rw [takeBits, dite_eq_left (j.isLt.trans_le h)]
  rfl

/-- Under the input bounds the argument of the scalar program is literally
the first `needed` bits of the chunk, in their original order. -/
theorem draw_eq {w p : ℕ} {q : ℚ} (hq : 0 < q) (hw : ratBits q ≤ w)
    (hp : 1 ≤ p) (c : ℚ) (x : Tape (tapeBound w p)) :
    draw p q c x = Scalar.program (.shifted c) q (delta p)
      (fun j => x (j.castLE (needed_le hq hw hp c))) := by
  exact congrArg (Scalar.program _ _ _) (funext (takeBits_apply (needed_le hq hw hp c) x))

/-- Every offset of every chunk has its own address. -/
def address {d b : ℕ} (i : Fin d) (j : Fin b) : Fin (d * b) :=
  ⟨i.val * b + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
    ((Nat.succ_mul i.val b) ▸ Nat.mul_le_mul_right b i.isLt : i.val * b + b ≤ d * b)⟩

theorem chunk_apply {d b : ℕ} (x : Tape (d * b)) (i : Fin d) (j : Fin b) :
    Scalar.chunk x i j = x (address i j) := rfl

theorem address_eq {d b : ℕ} (i : Fin d) (j : Fin b) :
    address i j = finProdFinEquiv (i, j) := by
  apply Fin.ext
  change i.val * b + j.val = j.val + b * i.val
  rw [Nat.mul_comm, Nat.add_comm]

theorem address_inj {d b : ℕ} {i k : Fin d} {j l : Fin b} :
    address i j = address k l ↔ i = k ∧ j = l := by
  rw [address_eq, address_eq, Equiv.apply_eq_iff_eq, Prod.mk.injEq]

/-- Viewed in consecutive chunks, a uniformly drawn flat tape is uniform
over all indexed tuples of chunks. This includes either dimension zero. -/
theorem chunks_law (d b : ℕ) :
    (Draw.uniform (Tape (d * b))).map (Scalar.chunk (n := d) (w := b)) =
      Draw.uniform (Fin d → Tape b) := by
  let e : Tape (d * b) ≃ (Fin d → Tape b) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.curry (Fin d) (Fin b) Bool)
  have he : Scalar.chunk (n := d) (w := b) = e := by
    funext x i j
    rw [chunk_apply, address_eq]
    rfl
  rw [he, Draw.uniform_map_equiv]

/-- Discarding a fixed amount of padding preserves the uniform law on the prefix. -/
theorem takeBits_law {m n : ℕ} (h : m ≤ n) :
    (Draw.uniform (Tape n)).map (takeBits m) = Draw.uniform (Tape m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have he : @takeBits m (m + k) = Scalar.front m k :=
    funext fun x => funext (takeBits_apply h x)
  have e := Draw.uniform_map_equiv (Fin.appendEquiv (α := Bool) m k).symm
  rw [Scalar.uniform_pair] at e
  have he' := congrArg (PMF.map Prod.fst) e
  rw [PMF.map_comp, PMF.map_bind] at he'
  simp only [PMF.map_comp, Function.comp_def] at he'
  rw [he]
  simp only [show ∀ x : Tape m, (Draw.uniform (Tape k)).map (fun _ => x) = PMF.pure x
    from fun x => PMF.map_const _ x, PMF.bind_pure] at he'
  exact he'

end CVPRelease.Reverse
