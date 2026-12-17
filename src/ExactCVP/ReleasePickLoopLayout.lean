import ExactCVP.ReleasePickLoopText

/-! # Entry, output, and word bounds in the common scan window -/

namespace CVPRelease.PickLoop

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open CVP.Parameters (ell)
open PickScan
open ExpLoop (Exact)

variable {m n i j H : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}

/-- Neither dyadic register nor any other writable register is an argument. -/
structure Source {m : ℕ} (a : Fin m → Fraction) (d : Arrays) (p : Fraction)
    (n : ℕ) (u : Memory) : Prop extends Resident a d u where
  rank : u 205 = (n : ℤ)
  vn : u 208 = p.num
  vd : u 209 = p.den

theorem Source.frame (src : Source a d p n u) (sep : Apart d m writes)
    (f : SameOutside writes u v) : Source a d p n v := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun r => (f _ (sep.num r)).trans (src.num r),
    fun r => (f _ (sep.den r)).trans (src.den r)⟩, ?_, ?_, ?_⟩
  all_goals
    refine (f _ (by decide)).trans ?_
    first | exact src.nb | exact src.ns | exact src.db | exact src.ds |
      exact src.len | exact src.rank | exact src.vn | exact src.vd

theorem Source.pair (src : Source a d p n u) (dy : u 206 = (Pick.N n : ℤ))
    (pow : u 207 = (power n i : ℤ)) : PairInput a d p n i u :=
  ⟨src.toResident, src.rank, dy, pow, src.vn, src.vd⟩

/-- The saved result is independent of the last pair's scratch registers. -/
structure Saved {m : ℕ} (xs : Fin m → ℚ) (s : ℚ) (n i : ℕ) (u : Memory) : Prop where
  index : u 50 = (i : ℤ)
  lo : u 51 = ((Pick.lowerCut xs s n i).val : ℤ)
  hi : u 52 = ((Pick.upperCut xs s n i).val : ℤ)
  gap : u 53 = (Pick.gap xs s n i : ℤ)
  pow : u 54 = (power n i : ℤ)

/-- Before the first visit only the sentinel has been written. -/
structure Best {m : ℕ} (xs : Fin m → ℚ) (s : ℚ) (n i : ℕ) (u : Memory) : Prop where
  gap : u 53 = (bestGap xs s n i : ℤ)
  saved : 0 < i → Saved xs s n (winner xs s n i) u

theorem Best.frame (b : Best xs s n i u) (f : ∀ r, 50 ≤ r → r ≤ 54 → v r = u r) :
    Best xs s n i v := by
  refine ⟨(f 53 (by decide) (by decide)).trans b.gap, fun pos => ?_⟩
  have h := b.saved pos
  constructor <;> refine (f _ (by decide) (by decide)).trans ?_
  all_goals first | exact h.index | exact h.lo | exact h.hi | exact h.gap | exact h.pow

/-- Constants used in all candidate iterations. -/
structure Rounded (n : ℕ) (u : Memory) : Prop where
  one : u 40 = 1
  zero : u 41 = 0
  log : u 44 = (ell n : ℤ)
  dy : u 206 = (Pick.N n : ℤ)

structure Control (n i j : ℕ) (u : Memory) : Prop extends Rounded n u where
  total : i+j = Pick.count n
  count : u 45 = (Pick.count n : ℤ)
  left : u 46 = (j : ℤ)
  index : u 47 = (i : ℤ)
  factor : u 48 = (power n 1 : ℤ)
  pow : u 207 = (power n i : ℤ)

theorem Control.frame (c : Control n i j u) (f : ∀ r, (40 ≤ r ∧ r ≤ 48) ∨
    r = 206 ∨ r = 207 → v r = u r) : Control n i j v := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, c.total, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    refine (f _ (by decide)).trans ?_
    first | exact c.one | exact c.zero | exact c.log | exact c.dy | exact c.count |
      exact c.left | exact c.index | exact c.factor | exact c.pow

structure Head {m : ℕ} (xs : Fin m → ℚ) (s : ℚ) (n i j : ℕ) (u : Memory) : Prop where
  ctlWords : Control n i j u
  best : Best xs s n i u

theorem Head.transfer (h : Head xs s n i j u) : Head xs s n i j (u.update ctl 1) := by
  have f := SameOutside.update_singleton u ctl 1
  refine ⟨h.ctlWords.frame ?_, h.best.frame ?_⟩
  · intro r hr
    exact f _ (by simp only [Finset.mem_singleton, show ctl = 256 from rfl]; omega)
  · intro r lo hi
    exact f _ (by simp only [Finset.mem_singleton, show ctl = 256 from rfl]; omega)

/-- The ordinary pair allowance covers all additional arithmetic. -/
structure Room (W : Window) (m n : ℕ) : Prop where
  top : 256 < W.hi
  len : m+1 ≤ W.hi
  dy : 24*(ell n+1)+2 ≤ (W.env 0).width
  rank : n.size+2 ≤ (W.env 0).width
  pow : ∀ k, k ≤ Pick.count n → (power n k).size ≤ (W.env 0).width

theorem room_of_layout (l : Layout W d m (pairWidth (uniformBits a p n))) : Room W m n := by
  have f := pair_le.mp (uniform_fit (a := a) (p := p) (Nat.zero_le (Pick.count n)))
  have dy : (Pick.N n).size ≤ uniformBits a p n := f.2.1
  have rank : n.size ≤ uniformBits a p n := f.1.2
  rw [Pick.N_eq, Nat.size_pow] at dy
  have wd := l.word
  rw [pairWidth_eq] at wd
  refine ⟨l.room, ?_, by omega, by omega, fun k hk => ?_⟩
  · have := l.top
    unfold cells at this
    omega
  · exact (pair_le.mp (uniform_fit (a := a) (p := p) hk)).2.2.trans (by omega)

theorem count_size (n : ℕ) : (Pick.count n).size ≤ 3 * ell n := by
  have w : (ell n).size ≤ ell n := Nat.size_le.mpr (ell n).lt_two_pow_self
  rw [Pick.count_eq, pow_succ, pow_two]
  exact (ScalarBounds.size_mul (ScalarBounds.size_mul w w) w).trans (by omega)

theorem Room.counter (l : Room W m n) (hi : i ≤ Pick.count n) :
    i.size ≤ (W.env 0).width :=
  (Nat.size_le_size hi).trans ((count_size n).trans (by have := l.dy; omega))

theorem power_next (n i : ℕ) : power n (i+1) = power n i * power n 1 := by
  change Pick.N n ^ (24*(i+1)) = Pick.N n ^ (24*i) * Pick.N n ^ 24
  rw [Nat.mul_succ, pow_add]

#print axioms room_of_layout
#print axioms Head.transfer
#print axioms power_next

end CVPRelease.PickLoop
