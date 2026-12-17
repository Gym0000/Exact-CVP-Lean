import ExactCVP.ReleaseTapeRAMClosed

/-!
# Computing the walk multiplier width on the RAM

Start with a power of two equal to 2. Double until the power covers N,
then continue doubling until it also covers h. Every doubling adds ten
bits to the length word. This computes the padded exponent even at ties
and when either or both arguments are zero.
-/

namespace CVPRelease.TapeRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

structure WalkArgs (m : LinftySVP.Algorithm.Memory) (p N h : ℕ) : Prop where
  base : m 200 = (p : ℤ)
  side : m 202 = (N : ℤ)
  height : m 203 = (h : ℤ)

def widthInit : Ops :=
  [.const r[20] 2, .const r[21] 10, .const r[201] 13, .add r[201] r[201] r[203],
    .sub r[22] r[202] r[20]]

def growOps (a : Fin 256) : Ops :=
  [.add r[20] r[20] r[20], .add r[201] r[201] r[21], .sub r[22] a r[20]]

def grow (a : Fin 256) : Text := .whilePos r[22] (block (growOps a))
def compareHeight : Ops := [.sub r[22] r[203] r[20]]

/-- Only register 201 of the descriptor bank is written by this phase. -/
def widthText : Text :=
  .seq (block widthInit) (.seq (grow r[202]) (.seq (block compareHeight) (grow r[203])))

def multiplierText : Text := .seq widthText numberText

theorem width_size : (lowered widthText).size = 22 := rfl
theorem multiplier_size : (lowered multiplierText).size = 52 := rfl

def widthWrites : Finset ℕ := {20, 21, 22, 201, 256}
def widthReads : Finset ℕ := {20, 21, 22, 201, 202, 203, 256}

def exponent (n : ℕ) := (max 2 n - 1).log2 + 1
def widthTicks (N h : ℕ) := 6 * exponent (max N h) + 6
def multiplierTicks (N h : ℕ) := widthTicks N h + numberTicks (Walk.multiplierBits N h)

theorem exponent_pos (n : ℕ) : 1 ≤ exponent n := Nat.succ_pos _

theorem exponent_le {n i : ℕ} (hi : 1 ≤ i) : exponent n ≤ i ↔ n ≤ 2^i := by
  have two : 2 ≤ (2:ℕ)^i := (Nat.pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by decide) hi)
  unfold exponent
  rw [Nat.succ_le_iff, Nat.log2_lt (by omega)]
  omega

theorem exponent_fits (n : ℕ) : n ≤ 2 ^ exponent n :=
  (exponent_le (exponent_pos n)).mp le_rfl

theorem exponent_mono {a b : ℕ} (h : a ≤ b) : exponent a ≤ exponent b :=
  (exponent_le (exponent_pos b)).mpr (h.trans (exponent_fits b))

theorem walk_width (N h : ℕ) :
    Walk.multiplierBits N h = exponent (max N h) * 10 + (h+3) := rfl

theorem multiplier_ticks_le (N h : ℕ) :
    multiplierTicks N h ≤ 18 * Walk.multiplierBits N h + 21 := by
  rw [multiplierTicks, widthTicks, number_ticks, walk_width]
  omega

/-- The maximum exponent for both loops and the final accumulator fit.
Neither N nor the doubling capacity is a data address. -/
structure Limits (w : Window) (h J : ℕ) : Prop where
  room : 257 < w.hi
  wide : J * 10 + (h+3) ≤ w.width

structure Growing (m : LinftySVP.Algorithm.Memory) (a : Fin 256) (n h i : ℕ) : Prop where
  arg : m a.val = (n : ℤ)
  power : m 20 = ((2^i : ℕ) : ℤ)
  ten : m 21 = 10
  test : m 22 = (n : ℤ) - ((2^i : ℕ) : ℤ)
  acc : m 201 = ((i*10 + (h+3) : ℕ) : ℤ)

variable {w : Window} {p N h J n i : ℕ} {m : LinftySVP.Algorithm.Memory} {a : Fin 256}

theorem Limits.word (lim : Limits w h J) {v : ℤ} (hv : v.natAbs ≤ 2^J) :
    bits v ≤ (w.env 0).width := by
  have small : v.natAbs < 2^(J+1) := hv.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  exact data_word ((Nat.size_le.mpr small).trans (by have := lim.wide; omega))

theorem Limits.natural (lim : Limits w h J) {v : ℕ} (hv : v ≤ 2^J) :
    addressBits v ≤ (w.env 0).width := lim.word (v := (v : ℤ)) hv

theorem Limits.acc (lim : Limits w h J) (hi : i ≤ J) :
    addressBits (i*10 + (h+3)) ≤ (w.env 0).width := by
  have small : addressBits (i*10 + (h+3)) ≤ i*10 + (h+3) :=
    Nat.size_le.mpr Nat.lt_two_pow_self
  exact data_word (w := w) (z := ((i*10 + (h+3) : ℕ) : ℤ))
    (small.trans (by have := lim.wide; omega))

theorem Growing.control (g : Growing m a n h i) : Growing (m.update ctl 1) a n h i := by
  constructor <;> simp [Finsupp.update_apply, g.arg, g.power, g.ten, g.test, g.acc,
    show ctl = 256 from rfl, Nat.ne_of_lt a.isLt]

theorem Growing.test_word (g : Growing m a n h i) (lim : Limits w h J)
    (fit : n ≤ 2^J) (hi : i ≤ J) : bits (m 22) ≤ (w.env 0).width := by
  have cap : (2:ℕ)^i ≤ 2^J := Nat.pow_le_pow_right (by decide) hi
  rw [g.test]
  apply lim.word
  have diff (x y b : ℕ) (hx : x ≤ b) (hy : y ≤ b) : ((x : ℤ) - y).natAbs ≤ b := by
    rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]
    omega
  exact diff n (2^i) (2^J) fit cap

theorem widthInit_ok (lim : Limits w h (exponent (max N h))) (args : WalkArgs m p N h) :
    Pilot.B.DrawBlock w widthInit m widthWrites (fun u => Growing u r[202] N h 1) := by
  have room := lim.room
  have both := exponent_fits (max N h)
  have hn := lim.natural ((le_max_left N h).trans both)
  have hh := lim.natural ((le_max_right N h).trans both)
  have h2 : bits (2 : ℤ) ≤ (w.env 0).width := address_word (i := 2) (by omega)
  have h10 : bits (10 : ℤ) ≤ (w.env 0).width := address_word (i := 10) (by omega)
  have h13 : bits (13 : ℤ) ≤ (w.env 0).width := address_word (i := 13) (by omega)
  constructor
  · simp [widthInit, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, args.side, args.height, hn, hh, h2, h10, h13]
    omega
  · simp [widthInit, writesIn, Named.Op.lower, Op.writeAddress, widthWrites]
  · constructor <;> simp [widthInit, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, args.side, args.height]
    omega

theorem grow_ok (lim : Limits w h J) (fit : n ≤ 2^J) (hi : i ≤ J)
    (reg : 202 ≤ a.val) (g : Growing m a n h i) :
    Pilot.B.DrawBlock w (growOps a) m widthWrites (fun u => Growing u a n h (i+1)) := by
  have room := lim.room
  have hn := lim.natural fit
  have cap := lim.natural (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
  have sum : bits (((2^i : ℕ) : ℤ) + ((2^i : ℕ) : ℤ)) ≤ (w.env 0).width := by
    have le : (2:ℕ)^i + 2^i ≤ 2^(J+1) := by
      rw [pow_succ]
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hi
      omega
    rw [← Nat.cast_add]
    refine data_word ((Nat.size_le.mpr (le.trans_lt
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)))).trans ?_)
    have := lim.wide
    omega
  have h10 : bits (10 : ℤ) ≤ (w.env 0).width := address_word (i := 10) (by omega)
  have ha : a.val ≠ 20 := by omega
  have hb : a.val ≠ 201 := by omega
  have hc : a.val ≠ 22 := by omega
  constructor
  · simp only [growOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, bank_address_zero, g.power, g.acc, g.ten,
      ha, hb, g.arg, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, Nat.reduceEqDiff, and_true]
    have wcap : bits ((2 : ℤ) ^ i) ≤ (w.env 0).width := by
      rw [← Nat.cast_ofNat (n := 2) (R := ℤ), ← Nat.cast_pow]
      exact cap
    have wacc : bits ((i : ℤ) * 10 + (h + 3)) ≤ (w.env 0).width := by
      have v : bits ((i*10+(h+3) : ℕ) : ℤ) ≤ (w.env 0).width := lim.acc hi
      simpa using v
    simp at sum
    simp
    omega
  · simp [growOps, writesIn, Named.Op.lower, Op.writeAddress, widthWrites]
  · constructor <;> simp [growOps, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, ha, hb, hc, g.arg, g.power, g.acc, g.ten, pow_succ]
    all_goals omega

end CVPRelease.TapeRAM
