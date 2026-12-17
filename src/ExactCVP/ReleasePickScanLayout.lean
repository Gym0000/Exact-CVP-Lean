import ExactCVP.ReleasePickScanText

/-! # Memory contract and intrinsic bounds for both calls -/

namespace CVPRelease.PickScan

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)


structure Arrays where
  nb : ℕ
  ns : ℕ
  db : ℕ
  ds : ℕ

def Arrays.num (d : Arrays) (j : ℕ) := d.nb + j*d.ns
def Arrays.den (d : Arrays) (j : ℕ) := d.db + j*d.ds

/-- Only accessed array words must avoid the write set. Any natural
stride works, including repeated reads of a single word. -/
structure Apart (d : Arrays) (m : ℕ) (E : Finset ℕ) : Prop where
  num : ∀ j : Fin m, d.num j.val ∉ E
  den : ∀ j : Fin m, d.den j.val ∉ E

structure Resident {m : ℕ} (a : Fin m → Fraction) (d : Arrays) (u : Memory) : Prop where
  nb : u 200 = (d.nb : ℤ)
  ns : u 201 = (d.ns : ℤ)
  db : u 202 = (d.db : ℤ)
  ds : u 203 = (d.ds : ℤ)
  len : u 204 = (m : ℤ)
  num : ∀ j : Fin m, u (d.num j.val) = (a j).num
  den : ∀ j : Fin m, u (d.den j.val) = (a j).den

structure Input {m : ℕ} (a : Fin m → Fraction) (d : Arrays) (b : ℕ) (p : Fraction)
    (u : Memory) : Prop extends Resident a d u where
  budget : u 30 = (b : ℤ)
  sn : u 31 = p.num
  sd : u 32 = p.den

structure PairInput {m : ℕ} (a : Fin m → Fraction) (d : Arrays) (p : Fraction)
    (n i : ℕ) (u : Memory) : Prop extends Resident a d u where
  rank : u 205 = (n : ℤ)
  dyadic : u 206 = (Pick.N n : ℤ)
  pow : u 207 = (power n i : ℤ)
  vn : u 208 = p.num
  vd : u 209 = p.den

variable {m n i b H : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {E F : Finset ℕ}

theorem Apart.sub (h : Apart d m E) (sub : F ⊆ E) : Apart d m F :=
  ⟨fun j hit => h.num j (sub hit), fun j hit => h.den j (sub hit)⟩

theorem Resident.frame (h : Resident a d u) (sep : Apart d m E) (sub : E ⊆ pairWrites)
    (fr : SameOutside E u v) : Resident a d v := by
  have f := fr.mono sub
  exact ⟨(f 200 (by decide)).trans h.nb, (f 201 (by decide)).trans h.ns,
    (f 202 (by decide)).trans h.db, (f 203 (by decide)).trans h.ds,
    (f 204 (by decide)).trans h.len, fun j => (fr _ (sep.num j)).trans (h.num j),
    fun j => (fr _ (sep.den j)).trans (h.den j)⟩

theorem Input.frame (h : Input a d b p u) (sep : Apart d m scanWrites)
    (fr : SameOutside scanWrites u v) : Input a d b p v :=
  ⟨h.toResident.frame sep subset_pair fr, (fr 30 (by decide)).trans h.budget,
    (fr 31 (by decide)).trans h.sn, (fr 32 (by decide)).trans h.sd⟩

theorem PairInput.frame (h : PairInput a d p n i u) (sep : Apart d m pairWrites)
    (fr : SameOutside pairWrites u v) : PairInput a d p n i v :=
  ⟨h.toResident.frame sep (Finset.Subset.refl _) fr, (fr 205 (by decide)).trans h.rank,
    (fr 206 (by decide)).trans h.dyadic, (fr 207 (by decide)).trans h.pow,
    (fr 208 (by decide)).trans h.vn, (fr 209 (by decide)).trans h.vd⟩

/-- One address ceiling also covers the stride and index operands. -/
def cells (d : Arrays) (m : ℕ) :=
  257 + m + d.num m + d.ns + d.den m + d.ds

def scanWidth (H : ℕ) := 4*H+3
def pairWidth (H : ℕ) := scanWidth (9*H)

def window (d : Arrays) (m width : ℕ) : Window :=
  ⟨258, cells d m, width, Nat.le_refl _⟩

/-- No width of initial scratch enters the meter. -/
def fieldBits (a : Fin m → Fraction) (p : Fraction) :=
  max (max (ScalarBounds.bits p.num.natAbs) (ScalarBounds.bits p.den.natAbs))
    (RationalReader.maximum fun j => max (ScalarBounds.bits (a j).num.natAbs) (ScalarBounds.bits (a j).den.natAbs))

def scanBits (a : Fin m → Fraction) (b : ℕ) (p : Fraction) :=
  max (fieldBits a p) (ScalarBounds.bits b)

def pairBits (a : Fin m → Fraction) (p : Fraction) (n i : ℕ) :=
  max (max (fieldBits a p) (ScalarBounds.bits n))
    (max (ScalarBounds.bits (Pick.N n)) (ScalarBounds.bits (power n i)))

theorem fields_le : fieldBits a p ≤ H ↔
    (bits p.num ≤ H ∧ bits p.den ≤ H) ∧ ∀ j, bits (a j).num ≤ H ∧ bits (a j).den ≤ H := by
  simp only [fieldBits, max_le_iff, VarianceRAM.maximum_le, ScalarBounds.bits_eq_size]
  rfl

theorem scan_le : scanBits a b p ≤ H ↔
    ((bits p.num ≤ H ∧ bits p.den ≤ H) ∧ ∀ j, bits (a j).num ≤ H ∧ bits (a j).den ≤ H) ∧
      bits (b : ℤ) ≤ H := by
  rw [scanBits, max_le_iff, fields_le, ScalarBounds.bits_eq_size]
  rfl

theorem pair_le : pairBits a p n i ≤ H ↔
    (fieldBits a p ≤ H ∧ bits (n : ℤ) ≤ H) ∧
      bits (Pick.N n : ℤ) ≤ H ∧ bits (power n i : ℤ) ≤ H := by
  simp only [pairBits, max_le_iff, ScalarBounds.bits_eq_size]
  rfl

structure Layout (W : Window) (d : Arrays) (m width : ℕ) : Prop where
  top : cells d m ≤ W.hi
  wide : width ≤ W.width

variable {D : ℕ}

theorem tight (d : Arrays) (m D : ℕ) : Layout (window d m D) d m D := ⟨le_rfl, le_rfl⟩

namespace Layout
variable (l : Layout W d m D)
include l

theorem word : D ≤ (W.env 0).width := l.wide.trans (by simp only [Window.env]; omega)

theorem room : 256 < W.hi := by
  have := l.top
  unfold cells at this
  omega

theorem len : m ≤ W.hi := by
  have := l.top
  unfold cells at this
  omega

theorem num (j : Fin m) : d.num j.val < W.hi := by
  have := l.top
  have := Nat.mul_le_mul_right d.ns j.isLt.le
  unfold cells Arrays.num at *
  omega

theorem den (j : Fin m) : d.den j.val < W.hi := by
  have := l.top
  have := Nat.mul_le_mul_right d.ds j.isLt.le
  unfold cells Arrays.den at *
  omega

end Layout

#print axioms window
#print axioms scanBits
#print axioms pairBits
#print axioms scanWidth
#print axioms pairWidth
#print axioms PairInput.frame

end CVPRelease.PickScan
