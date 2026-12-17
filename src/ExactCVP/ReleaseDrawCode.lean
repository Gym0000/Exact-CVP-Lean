import ExactCVP.Base

/-!
The scalar reader. On entry, registers 200 and 201 hold the base and the number of
tags. Both are read-only. Registers 20–24 and control cell 256 are the entire
write set. No scratch word has a required initial value.
-/

namespace CVPRelease.Draw
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

/-- Initialize accumulator, read cursor, countdown, and constant one. -/
def setup : Ops :=
  [.const r[20] 0, .add r[21] r[200] r[20], .add r[22] r[201] r[20], .const r[23] 1]

/-- Fetch the next tag, decode it, double and add, then advance both counters. -/
def readBit : Ops :=
  [.load r[24] r[21], .sub r[24] r[24] r[23], .add r[20] r[20] r[20],
    .add r[20] r[20] r[24], .add r[21] r[21] r[23], .sub r[22] r[22] r[23]]

def scan : Text := .whilePos r[22] (block readBit)

/-- Fixed text at every width, including zero. The result register is 20. -/
def packText : Text := .seq (block setup) scan

theorem packText_size : (lowered packText).size = 15 := rfl
theorem packText_clean : coinFree (lowered packText) = true := rfl

/-- A single exact breakpoint for every bit string of a given width. -/
def ticks (N : ℕ) : ℕ := 9 * N + 7

theorem ticks_le (N : ℕ) : ticks N ≤ 9 * (N + 1) := by unfold ticks; omega

def writes : Finset ℕ := {20, 21, 22, 23, 24, 256}

theorem ctrl_mem : ctl ∈ writes := by decide

theorem writes_subset_temps : writes ⊆ temps := by
  intro a ha
  simp only [writes, Finset.mem_insert, Finset.mem_singleton] at ha
  rw [mem_temps]
  omega

theorem separated_of_high {src : ℕ} (hs : 256 < src) (N : ℕ) :
    Disjoint writes (rg src N) :=
  Disjoint.mono_left writes_subset_temps (temps_disjoint_rg hs)

/-- No relation between the address bound and the numeric value of the ticket
is needed. The half-open source range may end exactly at the window limit. -/
structure Bounds (w : Window) (src N : ℕ) : Prop where
  room : 256 < w.hi
  end_le : src + N ≤ w.hi
  separate : Disjoint writes (rg src N)
  wide : N ≤ (w.env 0).width

theorem Bounds.of_high {w : Window} {src N : ℕ}
    (hs : 256 < src) (hend : src + N ≤ w.hi) (hw : N ≤ w.width) :
    Bounds w src N :=
  ⟨by omega, hend, separated_of_high hs N, hw.trans (by simp [Window.env]; omega)⟩

/-- The exact two argument words, plus the caller's tagged data. -/
structure InputAt (m : Memory) (src : ℕ) (xs : List Bool) : Prop where
  base : m 200 = (src : ℤ)
  len : m 201 = (xs.length : ℤ)
  data : Pilot.B.Tagged m src xs

theorem InputAt.frame {m u : Memory} {src : ℕ} {xs : List Bool}
    (h : InputAt m src xs) (sep : Disjoint writes (rg src xs.length))
    (fr : SameOutside writes m u) : InputAt u src xs := by
  refine ⟨(fr 200 (by decide)).trans h.base, (fr 201 (by decide)).trans h.len, fun i => ?_⟩
  have hi : src + i.val ∈ rg src xs.length := mem_rg.mpr ⟨by omega, by omega⟩
  exact (fr _ (fun hw => Finset.disjoint_left.mp sep hw hi)).trans (h.data i)

/-- The scalar is returned as a nonnegative integer word. The caller can
continue directly at the end of the input using register 21. -/
structure OutputAt (u : Memory) (src : ℕ) (xs : List Bool) : Prop where
  args : InputAt u src xs
  value : u 20 = (Pilot.B.pack xs : ℤ)
  cursor : u 21 = ((src + xs.length : ℕ) : ℤ)
  empty : u 22 = 0
  one : u 23 = 1
  control : u ctl = 1

theorem setup_writes (m : Memory) : writesIn writes setup m := by
  simp [writesIn, setup, Named.Op.lower, Op.writeAddress, writes]

theorem readBit_writes (m : Memory) : writesIn writes readBit m := by
  simp [writesIn, readBit, Named.Op.lower, Op.writeAddress, writes]

end CVPRelease.Draw
