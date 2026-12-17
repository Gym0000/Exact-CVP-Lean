import ExactCVP.ReleaseMoveDraw
import ExactCVP.ReleaseNetTape

/-!
# Three-word entry for one movement draw

The window and addresses below describe the execution. Only the fixed
instruction list is placed in the caller. There are no input-dependent
immediates or initialized work cells.
-/

namespace CVPRelease.MoveInit

open LinftySVP.Algorithm (Memory Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

/-- The complete memory precondition. -/
structure Entry (m : Memory) (p n H : ℕ) : Prop where
  rank : m 210 = (n : ℤ)
  height : m 211 = (H : ℤ)
  base : m 212 = (p : ℤ)

/-- First residue cell, immediately following the entire tagged tape. -/
def r (p n H : ℕ) := p + NetTape.length n H

/-- First matrix cell, immediately following the residue vector. -/
def q (p n H : ℕ) := r p n H + n

/-- Exclusive end of the row-major matrix, even for a zero rank. -/
def next (p n H : ℕ) := q p n H + n*n

/-- For setup alone, even the products fit in the address width. -/
def initWindow (p n H : ℕ) : Window := ⟨258, next p n H, 0, by decide⟩

/-- The draw needs additional width for the residue and Bézout arithmetic. -/
def window (p n H : ℕ) : Window :=
  ⟨258, next p n H, MovePlan.width n H, by decide⟩

variable {m u : Memory} {p n H : ℕ} {W : Window}

theorem layout_in (hp : 258 ≤ p) (endOK : next p n H ≤ W.hi)
    (wide : MovePlan.width n H ≤ W.width) :
    MovePlan.Layout W p (r p n H) (q p n H) n H :=
  ⟨hp, le_rfl, le_rfl, endOK, wide⟩

theorem layout (hp : 258 ≤ p) :
    MovePlan.Layout (window p n H) p (r p n H) (q p n H) n H :=
  layout_in hp le_rfl le_rfl

/-- Collect the two bin widths, offset, sign and magnitude without a logarithm opcode. -/
theorem length_formula (n H : ℕ) :
    NetTape.length n H = H.size + H.size + H + (H+17) + n*(H+17) := by
  rw [NetFront.size_eq]
  unfold NetTape.length Residue.budget
  omega

/-- Register 21 will be the number of successive positive quotients. -/
def count : Text := .seq (block NetFront.seed) Setup.sizeText

/-- The stride and the one-attempt reservation are both computed here. -/
def reserve : Ops :=
  [.const r[22] 17, .add r[22] r[211] r[22], .mul r[23] r[210] r[22]]

def measure : Ops :=
  [.add r[201] r[21] r[21], .add r[201] r[201] r[211],
   .add r[201] r[201] r[22], .add r[201] r[201] r[23]]

/-- Publish the tape base, residue base, matrix base and next free cell. -/
def publish : Ops :=
  [.const r[20] 0, .add r[200] r[212] r[20],
   .add r[225] r[200] r[201], .add r[226] r[225] r[210],
   .mul r[20] r[210] r[210], .add r[228] r[226] r[20]]

def text : Text :=
  .seq count (.seq (block reserve) (.seq (block measure) (block publish)))

def program (pc : ℕ) : Program := fragment ctl (lowered text) pc

theorem size : (lowered text).size = 25 := rfl

theorem program_length (pc : ℕ) : (program pc).length = 25 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, size]

theorem deterministic : coinFree (lowered text) = true := rfl

/-- The suffix is the original movement draw compiled at the fall-through PC. -/
def code (pc : ℕ) : Program := program pc ++ MoveDraw.code (pc+25)

theorem length (pc : ℕ) : (code pc).length = 336 := by
  rw [code, List.length_append, program_length, MoveDraw.length]

def ticks (H : ℕ) := 7 * H.size + 19

def writes : Finset ℕ := {20, 21, 22, 23, 200, 201, 225, 226, 228, 256}

@[simp] theorem mem_writes {a : ℕ} : a ∈ writes ↔
    20 ≤ a ∧ a ≤ 23 ∨ a = 200 ∨ a = 201 ∨ a = 225 ∨ a = 226 ∨ a = 228 ∨ a = 256 := by
  simp only [writes, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem Entry.keep (e : Entry m p n H) (fr : SameOutside writes m u) : Entry u p n H :=
  ⟨(fr 210 (by decide)).trans e.rank, (fr 211 (by decide)).trans e.height,
    (fr 212 (by decide)).trans e.base⟩

/-- The intermediate quantities remain available at the physical handoff. -/
structure Ready (p n H : ℕ) (m : Memory) : Prop extends
    MoveDraw.Start m p (r p n H) (q p n H) n H where
  bin : m 21 = (NetTape.binBits H : ℤ)
  stride : m 22 = ((H+17 : ℕ) : ℤ)
  budget : m 23 = (Residue.budget n H 1 : ℤ)
  square : m 20 = ((n*n : ℕ) : ℤ)
  frontier : m 228 = (next p n H : ℤ)

#print axioms count
#print axioms text
#print axioms program
#print axioms code
#print axioms writes
#print axioms size
#print axioms length
#print axioms layout
#print axioms length_formula
end CVPRelease.MoveInit
