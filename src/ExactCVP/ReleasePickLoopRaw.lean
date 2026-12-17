import ExactCVP.ReleasePickLoopRelease

/-! # Reading the specification straight from the physical memory -/

namespace CVPRelease.PickLoop

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open CVP.Parameters (ell)
open PickScan
open ExpLoop (Exact)

variable {u : Memory} {entry : State}

/-- These functions describe the original entry memory. No packing,
division or reduction of its fractions is part of the RAM text. -/
def descriptor (u : ℕ → ℤ) : Arrays :=
  ⟨(u 200).toNat, (u 201).toNat, (u 202).toNat, (u 203).toNat⟩

def rows (u : ℕ → ℤ) := (u 204).toNat
def rank (u : ℕ → ℤ) := (u 205).toNat
def scale (u : ℕ → ℤ) : Fraction := ⟨u 208, u 209⟩
def fields (u : ℕ → ℤ) (r : Fin (rows u)) : Fraction :=
  ⟨u ((descriptor u).num r.val), u ((descriptor u).den r.val)⟩
def value (p : Fraction) := Pick.fraction p.num.toNat p.den.toNat
def lengths (u : ℕ → ℤ) (r : Fin (rows u)) := value (fields u r)
def varianceSq (u : ℕ → ℤ) := value (scale u)

/-- Exactly the sign and separation conditions. The views can alias,
and nonnegative strides include zero. Nothing is required of 206–207. -/
structure Raw (u : Memory) : Prop where
  header : ∀ r, 200 ≤ r → r ≤ 204 → 0 ≤ u r
  original : 0 < u 205
  numerator : 0 < u 208
  denominator : 0 < u 209
  apart : Apart (descriptor u) (rows u) writes
  data : ∀ r, 0 ≤ (fields u r).num ∧ 0 < (fields u r).den

theorem represented {p : Fraction} (hn : 0 ≤ p.num) (hd : 0 < p.den) :
    Represents p (value p) := by
  refine ⟨hn, hd, ?_⟩
  rw [value, Pick.fraction_eq _ _ (show 0 < p.den.toNat by omega)]
  have num : (p.num.toNat : ℚ) = p.num := by exact_mod_cast Int.toNat_of_nonneg hn
  have den : (p.den.toNat : ℚ) = p.den := by exact_mod_cast Int.toNat_of_nonneg hd.le
  rw [num, den]

theorem Raw.source (h : Raw u) : Source (fields u) (descriptor u) (scale u) (rank u) u := by
  have get (r : ℕ) (lo : 200 ≤ r) (hi : r ≤ 204) : u r = ((u r).toNat : ℤ) :=
    (Int.toNat_of_nonneg (h.header _ lo hi)).symm
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun _ => rfl, fun _ => rfl⟩,
    (Int.toNat_of_nonneg h.original.le).symm, rfl, rfl⟩
  all_goals exact get _ (by decide) (by decide)

theorem Raw.values (h : Raw u) : ∀ r, Represents (fields u r) (lengths u r) :=
  fun r => represented (h.data r).1 (h.data r).2

theorem Raw.variance (h : Raw u) :
    Represents (scale u) (varianceSq u) ∧ 0 < varianceSq u := by
  have hs : Represents (scale u) (varianceSq u) := represented h.numerator.le h.denominator
  refine ⟨hs, ?_⟩
  rw [← hs.exactValue]
  exact div_pos (Int.cast_pos.mpr h.numerator) (Int.cast_pos.mpr h.denominator)

theorem raw_runs (h : Raw u) :
    Runs (searchWindow (fields u) (descriptor u) (scale u) (rank u)) text u
      (ticks (rows u) (rank u)) writes
      (Answer (fields u) (descriptor u) (scale u) (lengths u) (varianceSq u) (rank u)) :=
  intrinsic (show 0 < (u 205).toNat by have := h.original; omega) h.apart h.values h.variance.1 h.source

/-- A host may provide just a live machine state with well-formed inputs. -/
theorem raw_placed (h : Raw entry.mem) (live : entry.halted = false) :
    let u := entry.mem
    ∃ z, Answer (fields u) (descriptor u) (scale u) (lengths u) (varianceSq u) (rank u) z.mem ∧
      ∀ P, At P entry.pc (fragment ctl (lowered text) entry.pc) →
        ∀ L, entry.pc+110 ≤ L →
          Placed (fields u) (descriptor u) (scale u) (lengths u) (varianceSq u) (rank u)
            P entry z L :=
  placed (show 0 < (entry.mem 205).toNat by have := h.original; omega) h.apart h.values h.variance.1 h.source live

#print axioms descriptor
#print axioms fields
#print axioms lengths
#print axioms varianceSq
#print axioms raw_runs
#print axioms raw_placed

end CVPRelease.PickLoop
