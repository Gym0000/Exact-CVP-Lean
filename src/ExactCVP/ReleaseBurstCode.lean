import ExactCVP.ReleaseChronology
import ExactCVP.ReleaseSlots
import ExactCVP.Base

/-!
# Physical root burst

The only dynamic test is on register 21. It is zero if the row is
exhausted and otherwise contains the remaining quota. Total integer
division gives the nonempty bit without multiplying two large counts.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Burst

variable {u : ℕ}

/-- The side is the same bit as in `Chronology.Rows.arrive`. -/
def make (right : Bool) (i j : Fin u) : Chronology.Hit u :=
  if right then (i, j, i) else (i, i, j)

def opposite (r : Chronology.Rows u) (right : Bool) : Array (Fin u) :=
  if right then r.left else r.right

theorem arrive_eq (r : Chronology.Rows u) (right : Bool) (i : Fin u) (B : ℕ) :
    (r.arrive right i B).2 = Chronology.visit (opposite r right) (make right i) B 0 := by
  cases right <;> rfl

def words (h : Chronology.Hit u) : List ℤ := [h.1.val, h.2.1.val, h.2.2.val]

def encode (hs : List (Chronology.Hit u)) : List ℤ := hs.flatMap words

theorem encode_length (hs : List (Chronology.Hit u)) : (encode hs).length = 3 * hs.length := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    rw [encode, List.flatMap_cons, List.length_append, ← encode, ih, List.length_cons]
    rw [show (words h).length = 3 from rfl]
    omega

theorem visit_eq (row : Array (Fin u)) (right : Bool) (i : Fin u) (B : ℕ) :
    Chronology.visit row (make right i) B 0 =
      ⟨(row.toList.take B).map (make right i), min B row.size⟩ := by
  simp [Chronology.visit_spec]

/-- The initial count and the unit are set before the first guard. -/
def init : Ops := [.const r[20] 0, .const r[22] 1]

def testOps : Ops :=
  [.sub r[21] r[201] r[20], .ediv r[21] r[21] r[21], .mul r[21] r[21] r[204]]

def fetch : Ops := [.add r[23] r[200] r[20], .load r[23] r[23]]

/-- With incoming ID i and loaded partner j, set d = side * (j-i).
The two payload registers receive i+d and j-d. -/
def orient : Ops :=
  [.sub r[24] r[23] r[202], .mul r[24] r[24] r[203],
   .add r[25] r[202] r[24], .sub r[23] r[23] r[24]]

def put (r : Fin 256) : Ops := [.store r[205] r, .add r[205] r[205] r[22]]

def emit : Text :=
  .seq (block (put r[202])) (.seq (block (put r[25])) (block (put r[23])))

def advance : Ops := [.add r[20] r[20] r[22], .sub r[204] r[204] r[22]]

def setup : Text := .seq (block init) (block testOps)

def round : Text :=
  .seq (block fetch) (.seq (block orient) (.seq emit (.seq (block advance) (block testOps))))

def loop : Text := .whilePos r[21] round

/-- Fixed, deterministic text. The caller supplies registers 200 through 205. -/
def burst : Text := .seq setup loop

theorem burst_clean : coinFree (lowered burst) = true := rfl

theorem burst_size : (lowered burst).size = 27 := rfl

/-- Exact clock count, including the final test and transfer. -/
def ticks (n : ℕ) : ℕ := 20*n + 8

theorem ticks_linear (n : ℕ) : ticks n ≤ 20 * (1 + n) := by unfold ticks; omega

/-- Registers actually initialized on the zero-output path. -/
def startup : Finset ℕ := insert ctl (rg 20 3)

/-- Includes the two in-place results 204 and 205. -/
def regs : Finset ℕ := insert ctl (insert 204 (insert 205 (rg 20 6)))

def writes (q n : ℕ) : Finset ℕ := regs ∪ rg q (3*n)

/-- In particular, no unused output capacity is included. -/
def footprint (q n : ℕ) : Finset ℕ := if n = 0 then startup else writes q n

theorem mem_startup {x : ℕ} : x ∈ startup ↔ x = 256 ∨ (20 ≤ x ∧ x < 23) := by
  rw [startup, Finset.mem_insert, mem_rg]
  rfl

theorem mem_regs {x : ℕ} : x ∈ regs ↔
    x = 256 ∨ x = 204 ∨ x = 205 ∨ (20 ≤ x ∧ x < 26) := by
  simp only [regs, Finset.mem_insert, mem_rg]
  rfl

theorem mem_writes {x q n : ℕ} : x ∈ writes q n ↔ x ∈ regs ∨ q ≤ x ∧ x < q+3*n := by
  rw [writes, Finset.mem_union, mem_rg]

theorem startup_sub : startup ⊆ regs := by
  intro x hx
  rw [mem_startup] at hx
  rw [mem_regs]
  omega

theorem footprint_sub {q n : ℕ} : footprint q n ⊆ writes q n := by
  unfold footprint
  split
  · exact startup_sub.trans Finset.subset_union_left
  · exact Finset.Subset.refl _

theorem startup_footprint {q n : ℕ} : startup ⊆ footprint q n := by
  unfold footprint
  split
  · exact Finset.Subset.refl _
  · exact startup_sub.trans Finset.subset_union_left

end CVPRelease.Burst

