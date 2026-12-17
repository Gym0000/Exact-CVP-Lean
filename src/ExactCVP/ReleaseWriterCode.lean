import ExactCVP.ReleaseWire
import ExactCVP.Base

/-!
# A signed field writer for the physical integer RAM

The input is register 200. Register 201 points to the next output word, both
on entry and on return. All addresses in the text are fixed register numbers.
The two dynamic stores in the loops use pointers held in 201 and 27.
-/

namespace CVPRelease.Writer

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPBase.Encoding Pilot.B

/-- Install the constants, initial magnitude, negated test, positive sign tag
and the address at which a zero-width field would store its sign. -/
def startOps : Ops :=
  [.const r[20] 1, .const r[21] 2, .const r[22] 0,
   .add r[23] r[200] r[22], .sub r[24] r[22] r[200], .const r[25] 1,
   .add r[27] r[201] r[20]]

/-- The negative branch takes two instructions, exactly the cost of the
control transfer on the nonnegative branch. -/
def negativeOps : Ops :=
  [.add r[23] r[24] r[22], .const r[25] 2]

/-- Keep an independent copy of the magnitude in 24 for the second pass. -/
def prepare : Text :=
  .seq (block startOps)
    (.seq (.ifPos r[24] (block negativeOps) .skip) (.atom (.add r[24] r[23] r[22])))

/-- Advance the prospective sign address by two and the prefix cursor by one. -/
def countOps : Ops :=
  [.add r[27] r[27] r[21], .ediv r[23] r[23] r[21],
   .store r[201] r[21], .add r[201] r[201] r[20]]

def countLoop : Text := .whilePos r[23] (block countOps)

/-- Write the delimiter and sign. The public cursor now holds its final value. -/
def endsOps : Ops :=
  [.store r[201] r[20], .store r[27] r[25], .add r[201] r[27] r[20]]

/-- Peel the low bit and place it immediately to the left of the suffix. -/
def digitOps : Ops :=
  [.sub r[27] r[27] r[20], .emod r[26] r[24] r[21],
   .add r[26] r[26] r[20], .ediv r[24] r[24] r[21], .store r[27] r[26]]

def digitLoop : Text := .whilePos r[24] (block digitOps)

/-- A single closed text for all integers, field widths and destinations. -/
def writer : Text :=
  .seq prepare (.seq countLoop (.seq (block endsOps) digitLoop))

theorem writer_coinFree : coinFree (lowered writer) = true := rfl

/-- Each pass pays for its guard and backward transfer on every iteration.
Both failed tests include the final two-instruction forward transfer. -/
def ticks (d : ℕ) : ℕ := 20 + 15 * d

theorem ticks_linear (k : ℕ) : ticks k ≤ 20 * (k + 1) := by unfold ticks; omega

/-- Only eight scratch registers and the compiler's transfer cell. -/
def scratch : Finset ℕ := rg 20 8 ∪ {ctl}

/-- Include the cursor and the exact interval being written. -/
def writes (q len : ℕ) : Finset ℕ := scratch ∪ {201} ∪ rg q len

theorem mem_scratch {i : ℕ} :
    i ∈ scratch ↔ (20 ≤ i ∧ i < 28) ∨ i = 256 := by
  simp only [scratch, Finset.mem_union, mem_rg, Finset.mem_singleton]
  rfl

theorem mem_writes {q len i : ℕ} :
    i ∈ writes q len ↔ ((20 ≤ i ∧ i < 28) ∨ i = 256) ∨ i = 201 ∨ q ≤ i ∧ i < q + len := by
  simp only [writes, Finset.mem_union, mem_scratch, Finset.mem_singleton, mem_rg, or_assoc]

theorem ctl_in_scratch : ctl ∈ scratch := mem_scratch.mpr (.inr rfl)

theorem reg_frame {m u : Memory} {q len : ℕ} (lo : 257 < q)
    (fr : SameOutside (writes q len) m u) :
    u 200 = m 200 ∧ ∀ i : ℕ, 202 ≤ i → i ≤ 255 → u i = m i := by
  constructor
  · exact fr _ (by rw [mem_writes]; omega)
  · intro i hi hj
    exact fr _ (by rw [mem_writes]; omega)

/-- Observable return value and caller registers. -/
structure Result (m : Memory) (z : ℤ) (q : ℕ) (u : Memory) : Prop where
  tagged : Tagged u q (Signed.ofInt z).wire
  cursor : u 201 = ((q + (Signed.ofInt z).wire.length : ℕ) : ℤ)
  input : u 200 = z
  kept : ∀ i : ℕ, 202 ≤ i → i ≤ 255 → u i = m i

end CVPRelease.Writer

#print axioms CVPRelease.Writer.writer
#print axioms CVPRelease.Writer.writer_coinFree
