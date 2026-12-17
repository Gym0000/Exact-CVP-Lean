import ExactCVP.ReleaseBudgetGateText

/-! Logical inputs, integer accounting, and sufficient word widths. -/

namespace CVPRelease.BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)

/-- The data known before producing any group counts. -/
structure Request where
  c : Schedule
  n : ℕ
  u : ℕ
  v : ℕ
  pairs : ℕ

namespace Request

def total (d : Request) := d.u + d.v + d.pairs
def cap (d : Request) := Meter.limit d.c d.n
def price (d : Request) := Meter.tile d.c d.n
def limitExp (d : Request) := d.n - hot d.c d.n
def tileExp (d : Request) := 3 * CVP.Parameters.block d.n - CVP.Parameters.block d.n / d.c.h
def quota (d : Request) := (d.cap - d.total) / d.price
def pass (d : Request) := Meter.admitPairs d.c d.n d.u d.v d.pairs
def answer (d : Request) := Meter.accept d.c d.n d.u d.v d.pairs

theorem limitExp_le (d : Request) : d.limitExp ≤ d.n := Nat.sub_le ..
theorem tileExp_le (d : Request) : d.tileExp ≤ d.n := by
  apply (Nat.sub_le _ _).trans
  unfold CVP.Parameters.block
  omega

theorem cap_eq (d : Request) : d.cap = 512 * 2^d.limitExp := rfl
theorem price_eq (d : Request) : d.price = 2^d.tileExp := rfl
theorem price_pos (d : Request) : 0 < d.price := Nat.two_pow_pos _
theorem pass_iff (d : Request) : d.pass = true ↔ d.total ≤ d.cap := by
  simp [pass, Meter.admitPairs, total, cap]

theorem quota_iff (d : Request) (t : ℕ) : t ≤ d.quota ↔ d.price*t ≤ d.cap - d.total := by
  rw [quota, Nat.le_div_iff_mul_le d.price_pos, Nat.mul_comm]

theorem answer_of_pass {d : Request} (h : d.pass = true) (t : ℕ) :
    d.answer t = decide (t ≤ d.quota) := by
  unfold answer Meter.accept
  unfold pass at h
  rw [ite_eq_left h]
  simp only [quota_iff, price, cap, total]

theorem answer_of_fail {d : Request} (h : d.pass = false) (t : ℕ) : d.answer t = false := by
  unfold answer Meter.accept
  unfold pass at h
  simp [h]

/-- A single unsigned data width suffices, independently of the rank.
The division bounds are the release schedule constraints. -/
structure Fits (d : Request) (B : ℕ) : Prop where
  hmin : 2 ≤ d.c.h
  qmin : 100000 ≤ d.c.q
  h : d.c.h < 2^B
  q : d.c.q < 2^B
  u : d.u < 2^B
  v : d.v < 2^B
  pairs : d.pairs < 2^B

/-- Bank layout. These words are never modified by either gate. -/
structure AtInput (d : Request) (m : Memory) : Prop where
  n : m 200 = (d.n : ℤ)
  h : m 201 = (d.c.h : ℤ)
  q : m 202 = (d.c.q : ℤ)
  u : m 203 = (d.u : ℤ)
  v : m 204 = (d.v : ℤ)
  pairs : m 205 = (d.pairs : ℤ)

/-- The balance can be negative on rejection. No conversion to a natural
occurs until the first test has succeeded. -/
structure Ready (d : Request) (m : Memory) : Prop extends d.AtInput m where
  bit : m 210 = (d.pass.toNat : ℤ)
  balance : m 212 = (d.cap : ℤ) - d.total

end Request

/-- The only indirect read uses the pointer at 206. -/
structure CountAt (m : Memory) (p t : ℕ) : Prop where
  ptr : m 206 = (p : ℤ)
  word : m p = (t : ℤ)

/-- Caller-provided space for register words. No condition on old scratch. -/
structure Room (w : Window) (n B : ℕ) : Prop where
  bank : 256 < w.hi
  width : n+B+10 ≤ w.width

def Word (w : Window) (x : ℕ) := bits (x : ℤ) ≤ (w.env 0).width

variable {w : Window} {n B x y : ℕ}

theorem Word.mono (h : Word w x) (le : y ≤ x) : Word w y :=
  (Nat.size_le_size le).trans h

theorem Word.diff (hx : Word w x) (hy : Word w y) :
    bits ((x : ℤ) - y) ≤ (w.env 0).width := by
  change Nat.size ((x : ℤ) - y).natAbs ≤ _
  apply Nat.size_le.mpr
  have a : x < 2^(w.env 0).width := Nat.size_le.mp hx
  have b : y < 2^(w.env 0).width := Nat.size_le.mp hy
  omega

namespace Room

theorem pow (r : Room w n B) {e : ℕ} (he : e ≤ n+B+9) : Word w (2^e) := by
  apply data_word
  change Nat.size (2^e) ≤ w.width
  exact Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by have := r.width; omega))

theorem small (r : Room w n B) (hx : x ≤ 512) : Word w x :=
  (r.pow (e := 9) (by omega)).mono hx

theorem rank (r : Room w n B) : Word w n :=
  (r.pow (e := n) (by omega)).mono (Nat.lt_two_pow_self).le

theorem data (r : Room w n B) (hx : x < 2^B) : Word w x :=
  (r.pow (e := B) (by omega)).mono hx.le

theorem total {d : Request} (r : Room w d.n B) (fit : d.Fits B) : Word w d.total := by
  apply (r.pow (e := B+2) (by omega)).mono
  rw [pow_add]
  have hu := fit.u
  have hv := fit.v
  have hp := fit.pairs
  unfold Request.total
  omega

theorem cap (d : Request) (r : Room w d.n B) : Word w d.cap := by
  rw [d.cap_eq, Nat.mul_comm, show 512 = 2^9 from rfl, ← pow_add]
  exact r.pow (by have := d.limitExp_le; omega)

theorem price (d : Request) (r : Room w d.n B) : Word w d.price :=
  r.pow (by have := d.tileExp_le; change d.tileExp ≤ _; omega)

theorem quota (d : Request) (r : Room w d.n B) : Word w d.quota :=
  (r.cap d).mono ((Nat.div_le_self _ _).trans (Nat.sub_le ..))

end Room

end CVPRelease.BudgetGate
