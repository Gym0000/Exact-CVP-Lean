import ExactCVP.ReleaseDigitRAMTrace

/-!
# A placement-independent bound on every operand and every new word

The address width includes the one-past cursor. The larger of that width
and the payload width suffices even immediately after a multiplication.
-/

namespace CVPRelease.DigitRAM

open LinftySVP.Algorithm (bits Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib.Compose
open Tiny (window leafCount)
open Backsolve (digits)

def dataBits (out n a : ℕ) := max (width n a) (high out n).size

variable {W : Window} {out n a k p : ℕ} {m : Memory}

theorem data_code (out n a : ℕ) : MixedRadix.codeBits n ≤ dataBits out n a :=
  (le_max_left ..).trans (le_max_left ..)

theorem data_ordinal (out n a : ℕ) : bits (a : ℤ) ≤ dataBits out n a :=
  (le_max_right ..).trans (le_max_left ..)

theorem data_address (a : ℕ) (h : p ≤ out+n) : bits (p : ℤ) ≤ dataBits out n a :=
  (Nat.size_le_size (h.trans (le_max_right ..))).trans (le_max_right ..)

theorem data_two (out n a : ℕ) : 2 ≤ dataBits out n a :=
  (show 2 ≤ (257 : ℕ).size by decide).trans
    ((Nat.size_le_size (le_max_left ..)).trans (le_max_right ..))

theorem data_one (out n a : ℕ) : 1 ≤ dataBits out n a :=
  Nat.le_of_succ_le (data_two ..)

theorem init_words (args : Args out n a m) :
    WordSafe (block initOps) m 7 (dataBits out n a) := by
  apply WordSafe.ofBlock
  have three : bits (3 : ℤ) ≤ dataBits out n a := data_two ..
  simp [BlockWords, initOps, Named.Op.lower, instruction, eval, writeAddress, operands,
    Finsupp.update_apply, args.rank, args.dest, -LinftySVP.Search.bits_natCast,
    data_address a (Nat.le_add_left n out), data_address a (Nat.le_add_right out n),
    data_one, three]

theorem radix_words (i : Fin n) (h : Live k p i.val m) (out a : ℕ) :
    WordSafe (block radixOps) m 3 (dataBits out n a) := by
  apply WordSafe.ofBlock
  have b := arithmetic a i
  have w := data_code out n a
  simp [BlockWords, radixOps, Named.Op.lower, instruction, eval, writeAddress, operands,
    Finsupp.update_apply, h.one, h.radius, h.denom, -LinftySVP.Search.bits_natCast, data_one,
    b.radius.trans w, b.twice.trans w, b.base.trans w, b.denom.trans w, next_count,
    b.modulus.trans w]

theorem digit_words (i : Fin n) (h : Live k p i.val m) (ord : m 211 = (a : ℤ))
    (d : m 25 = (leafCount (i.val+1) : ℤ)) (out : ℕ) :
    WordSafe (block digitOps) m 3 (dataBits out n a) := by
  apply WordSafe.ofBlock
  have b := arithmetic a i
  have w := data_code out n a
  simp [BlockWords, digitOps, Named.Op.lower, instruction, eval, writeAddress, operands,
    Finsupp.update_apply, h.radius, h.denom, d, ord, -LinftySVP.Search.bits_natCast,
    data_ordinal, b.modulus.trans w, b.denom.trans w, b.radius.trans w, b.residue.trans w,
    b.quotient.trans w, digit_eq a i, b.signed.trans w]

theorem store_words (i : Fin n) (ptr : m 23 = (p : ℤ)) (z : m 26 = digits n a i)
    (hp : p < out+n) : WordSafe (block storeOps) m 1 (dataBits out n a) := by
  apply WordSafe.ofBlock
  simp [BlockWords, storeOps, Named.Op.lower, instruction, eval, writeAddress, operands,
    ptr, z, -LinftySVP.Search.bits_natCast, data_address a hp.le,
    (arithmetic a i).signed.trans (data_code out n a)]

theorem advance_words (i : Fin n) (h : Live (k+1) p i.val m) (hk : k < n)
    (hp : p < out+n) (d : m 25 = (leafCount (i.val+1) : ℤ)) (a : ℕ) :
    WordSafe (block advanceOps) m 5 (dataBits out n a) := by
  apply WordSafe.ofBlock
  have b := arithmetic a i
  have w := data_code out n a
  have ht := data_two out n a
  have three : bits (3 : ℤ) ≤ dataBits out n a := ht
  have current : bits ((k : ℤ)+1) ≤ dataBits out n a := by
    rw [← Int.natCast_succ]
    exact data_address _ (by omega)
  have next : bits ((p : ℤ)+1) ≤ dataBits out n a := by
    rw [← Int.natCast_succ]
    exact data_address _ hp
  have count : bits (k : ℤ) ≤ dataBits out n a := data_address _ (by omega)
  simp [BlockWords, advanceOps, Named.Op.lower, instruction, eval, writeAddress, operands,
    Finsupp.update_apply, h.one, h.radius, h.multiplier, h.ptr, h.three, h.left, d,
    -LinftySVP.Search.bits_natCast, data_one, three, data_address a hp.le, current, next, count,
    b.modulus.trans w, b.radius.trans w, b.scaled.trans w, toggle,
    (factor_bits i.val).trans ht, (factor_bits (i.val+1)).trans ht]

theorem body_words (i : Fin n) (lay : Layout W out n a) (hk : k < n)
    (h : Live (k+1) (out+i.val) i.val m) (ord : m 211 = (a : ℤ)) :
    WordSafe body m 12 (dataBits out n a) := by
  obtain ⟨x, rad, d⟩ := radix_exact i lay h
  have hx : Live (k+1) (out+i.val) i.val x :=
    h.keep fun r _ ne _ => rad.frame r (by simpa using ne)
  have ax := (rad.frame 211 (by decide)).trans ord
  obtain ⟨y, digit, z⟩ := digit_exact i lay hx ax d
  have hy : Live (k+1) (out+i.val) i.val y :=
    hx.keep fun r _ _ ne => digit.frame r (by simpa using ne)
  obtain ⟨v, put, _⟩ := store_exact i lay hy.ptr z
  have keep (r : ℕ) (hr : r ∈ fixed) : v r = y r :=
    put.frame _ (by rw [Finset.mem_singleton]; exact fun e => (lay.slot i).2 (e ▸ hr))
  have hv := hy.keep (u := v) fun r hr _ _ => keep r hr
  have dv := (keep 25 (by decide)).trans ((digit.frame 25 (by decide)).trans d)
  have hp := Nat.add_lt_add_left i.isLt out
  have calcWords := (radix_words i h out a).seq rad.steps (digit_words i hx ax d out)
  have saveWords := (store_words i hy.ptr z hp).seq put.steps (advance_words i hv hk hp dv a)
  exact calcWords.seq (rad.steps.seq digit.steps) saveWords

#print axioms dataBits
#print axioms init_words
#print axioms body_words

end CVPRelease.DigitRAM
