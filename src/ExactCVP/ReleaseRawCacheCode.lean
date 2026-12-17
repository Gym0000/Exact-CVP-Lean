import ExactCVP.ReleaseCacheRAM
import ExactCVP.ReleaseFlagLayout
import ExactCVP.ReleaseGramRebase

/-!
# Rebuilding the cache after the first change of basis

The first four instructions save the three pointers before the Gram code takes
over 215 and 216. The next eight establish the cache calling convention. On
return, 230 still points at the cache and 216 contains the rank. The last
block replaces the cache arguments with the three size reduction arguments.
-/

namespace CVPRelease.RawCache

open LinftySVP.Algorithm (bits Memory Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)

/-- The first word after the Gram columns and their appended target. -/
def base (f m n : ℕ) := f + (n+1)*m

/-- The first free word after writing the original denominator. -/
def dest (f m n : ℕ) := base f m n + CacheRAM.cells n

def window (f m n w : ℕ) : Window :=
  ⟨258, dest f m n, 3 * GramActual.field m n w, by decide⟩

/-- No scratch register, including the multiplier for copies, is an input. -/
def setupOps : Ops :=
  [.const r[232] 1,
   .mul r[244] r[215] r[232], .mul r[245] r[216] r[232], .mul r[246] r[217] r[232],
   .mul r[210] r[241] r[232], .mul r[211] r[217] r[232], .mul r[212] r[215] r[232],
   .mul r[216] r[240] r[232], .mul r[231] r[243] r[232],
   .add r[230] r[240] r[232], .mul r[230] r[230] r[241], .add r[230] r[217] r[230]]

/-- First save a and n, then form (a + 1) + n * (n + 3) in register 232. -/
def finishOps : Ops :=
  [.const r[232] 1, .mul r[231] r[230] r[232], .mul r[230] r[216] r[232],
   .add r[232] r[231] r[232], .const r[210] 3, .add r[210] r[230] r[210],
   .mul r[210] r[230] r[210], .add r[232] r[232] r[210]]

/-- One closed image for every pair of dimensions and all legal placements. -/
def text : Text := .seq (block setupOps) (.seq CacheRAM.fullText (block finishOps))
def program := GramRAM.code text
def ticks (m n : ℕ) := 12 + (CacheRAM.fullTicks m n + 8)

def setupWrites := rg 244 3 ∪ (rg 210 3 ∪ insert 216 (rg 230 3))
def finishWrites := insert 210 (rg 230 3)
def writes (f m n : ℕ) :=
  setupWrites ∪ (CacheRAM.fullWrites f (base f m n) m n ∪ finishWrites)

theorem setup_size : (lowered (block setupOps)).size = 12 := rfl
theorem finish_size : (lowered (block finishOps)).size = 8 := rfl
theorem text_size : (lowered text).size = 183 := rfl
theorem program_length (pc : ℕ) : (program pc).length = 183 := GramRAM.code_length ..
theorem coin_free : coinFree (lowered text) = true := rfl

/-- The actual middle image starts immediately after the twelve adapter instructions. -/
theorem placement {P : Program} {pc : ℕ} (h : At P pc (program pc)) :
    At P pc (GramRAM.code (block setupOps) pc) ∧
    At P (pc+12) (CacheRAM.fullProgram (pc+12)) ∧
    At P (pc+12+163) (GramRAM.code (block finishOps) (pc+12+163)) :=
  ⟨h.first, h.second.first, h.second.second⟩

/-- The only six register values read from the caller. -/
structure Registers (x u f m n : ℕ) (D : ℤ) (s : Memory) : Prop where
  cols : s 215 = (x : ℤ)
  change : s 216 = (u : ℤ)
  free : s 217 = (f : ℤ)
  rank : s 240 = (n : ℤ)
  rows : s 241 = (m : ℤ)
  den : s 243 = D

structure Layout (x u f m n : ℕ) : Prop where
  high : 258 ≤ x
  columns : x + (n+1)*m ≤ u
  transform : u + n*n ≤ f

variable {x u f m n w : ℕ} {D : ℤ}

structure Input (x u f : ℕ) (D : ℤ) (X : Data m n) (y : Column m) (s : Memory) : Prop where
  regs : Registers x u f m n D s
  layout : Layout x u f m n
  packed : GramRAM.Packed s x X y
  clean : Guest.Clean f s

theorem Layout.source (h : Layout x u f m n) : x + (n+1)*m ≤ f :=
  h.columns.trans ((Nat.le_add_right ..).trans h.transform)

theorem Layout.highFree (h : Layout x u f m n) : 258 ≤ f :=
  h.high.trans ((Nat.le_add_right ..).trans h.source)

theorem Layout.sep (h : Layout x u f m n) :
    Disjoint (rg x ((n+1)*m)) (rg f ((n+1)*m)) :=
  apart_disjoint (.inl h.source)

theorem Layout.cache (h : Layout x u f m n) (w : ℕ) :
    CacheRAM.Layout (window f m n w) f x (base f m n) m n := by
  have hf := h.highFree
  have hx := h.source
  have ha : f ≤ base f m n := Nat.le_add_right ..
  have hd : base f m n ≤ (window f m n w).hi := Nat.le_add_right ..
  exact ⟨hf, h.high, hf.trans ha, hd, hx.trans (ha.trans hd), le_rfl,
    apart_disjoint (.inl le_rfl), apart_disjoint (.inl (hx.trans ha))⟩

theorem den_fits (f m n : ℕ) (hd : bits D ≤ w) :
    bits D ≤ ((window f m n w).env 0).width := by
  apply data_word
  simp only [window, GramActual.field_eq]
  omega

#print axioms setupOps
#print axioms finishOps
#print axioms text
#print axioms program
#print axioms ticks
#print axioms writes
#print axioms window
#print axioms setup_size
#print axioms finish_size
#print axioms text_size
#print axioms placement
#print axioms Layout.source
#print axioms Layout.highFree
#print axioms Layout.sep
#print axioms Layout.cache
#print axioms den_fits

end CVPRelease.RawCache
