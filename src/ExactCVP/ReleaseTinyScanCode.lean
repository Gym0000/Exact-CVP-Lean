import ExactCVP.ReleaseDigitRAM
import ExactCVP.ReleaseBackRAM
import ExactCVP.ReleaseScoreRAM

/-!
# A single copy of each kernel inside the leaf loop

The caller supplies n in 210, b in 213, the first free high address in 216
and C in 218. The first n free words hold offsets. Back substitution writes
directly into the final table. Its cursor in 214 and the ordinal in 31
advance together. Register 30 initially contains a single start token.
-/

namespace CVPRelease.TinyScan

open LinftySVP.Algorithm (Memory bits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec digits solve)
open Tiny (leafCount)
open ScoreRAM (Traced)
open Edge (RowAt TableAt ExactRun Observed Log)

open RSA.Machine.Primitives

def initOps : Ops :=
  [.const ⟨30, by decide⟩ 1,
   .const ⟨31, by decide⟩ 0,
   .const ⟨215, by decide⟩ 1,
   .const ⟨217, by decide⟩ 1,
   .add ⟨214, by decide⟩ ⟨216, by decide⟩ ⟨210, by decide⟩,
   .mul ⟨219, by decide⟩ ⟨214, by decide⟩ ⟨217, by decide⟩]

def digitOps : Ops :=
  [.mul ⟨211, by decide⟩ ⟨31, by decide⟩ ⟨217, by decide⟩,
   .mul ⟨212, by decide⟩ ⟨216, by decide⟩ ⟨217, by decide⟩]

def backOps : Ops :=
  [.mul ⟨211, by decide⟩ ⟨210, by decide⟩ ⟨217, by decide⟩,
   .mul ⟨212, by decide⟩ ⟨218, by decide⟩ ⟨217, by decide⟩]

def advanceOps : Ops :=
  [.add ⟨31, by decide⟩ ⟨31, by decide⟩ ⟨217, by decide⟩,
   .sub ⟨30, by decide⟩ ⟨220, by decide⟩ ⟨31, by decide⟩,
   .add ⟨214, by decide⟩ ⟨214, by decide⟩ ⟨210, by decide⟩]

/-- Supply the score destination, table base and row count in that order. -/
def returnOps : Ops :=
  [.mul ⟨216, by decide⟩ ⟨214, by decide⟩ ⟨217, by decide⟩,
   .mul ⟨214, by decide⟩ ⟨219, by decide⟩ ⟨217, by decide⟩,
   .mul ⟨215, by decide⟩ ⟨220, by decide⟩ ⟨217, by decide⟩]

def digitCall : Text := .seq (block digitOps) DigitRAM.text
def backCall : Text := .seq (block backOps) BackRAM.backText
def body : Text := .seq (.seq digitCall backCall) (block advanceOps)
def loopText : Text := .whilePos ⟨30, by decide⟩ body
def text : Text := .seq (.seq (block initOps) loopText) (block returnOps)
def program (pc : ℕ) : Program := fragment ctl (lowered text) pc

theorem clean : coinFree (lowered text) = true := rfl
theorem text_size : (lowered text).size = 102 := rfl
theorem length (pc : ℕ) : (program pc).length = 102 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, text_size]

def bodyTicks (n : ℕ) := ((2 + DigitRAM.ticks n) + (2 + BackRAM.backTicks n n)) + 3
def period (n : ℕ) := bodyTicks n + 3
def ticks (n : ℕ) := 6 + (leafCount n * period n + 3) + 3

theorem period_eq (n : ℕ) : period n = 10*n*n + 51*n + 32 := by
  rw [period, bodyTicks, DigitRAM.ticks_eq, BackRAM.ticks_eq]
  ring

theorem ticks_eq (n : ℕ) : ticks n = leafCount n * (10*n*n + 51*n + 32) + 12 := by
  rw [ticks, period_eq]
  omega

theorem ticks_le (n : ℕ) : ticks n ≤ (1 + leafCount n) * (32*(n+1)*(n+1)) := by
  have p : period n ≤ 32*(n+1)*(n+1) := by rw [period_eq]; nlinarith
  have := Nat.mul_le_mul_left (leafCount n) p
  have : 12 ≤ 32*(n+1)*(n+1) := by nlinarith
  rw [ticks, Nat.add_mul, Nat.one_mul]
  omega

/-- Resident matrix, resident right-hand side and start of the writable region. -/
structure Ports where
  matrix : ℕ
  target : ℕ
  free : ℕ

def base (p : Ports) (n : ℕ) := p.free + n
def cursor (p : Ports) (n a : ℕ) := base p n + a*n
def stop (p : Ports) (n : ℕ) := cursor p n (leafCount n)
def ports (p : Ports) (n a : ℕ) : BackRAM.Ports :=
  ⟨p.matrix, p.target, cursor p n a, 1, p.free, true⟩

theorem cursor_step (p : Ports) (n a : ℕ) :
    cursor p n (a+1) = cursor p n a + n := by
  rw [cursor, cursor, Nat.succ_mul, Nat.add_assoc]

def low : Finset ℕ :=
  rg 20 12 ∪ {202, 211, 212, 214, 215, 216, 217, 219, 220, 256}

def writes (p : Ports) (n : ℕ) := low ∪ rg p.free (n + leafCount n * n)

theorem mem_low {x : ℕ} : x ∈ low ↔
    (20 ≤ x ∧ x < 32) ∨ x = 202 ∨ x = 211 ∨ x = 212 ∨ x = 214 ∨ x = 215 ∨
    x = 216 ∨ x = 217 ∨ x = 219 ∨ x = 220 ∨ x = 256 := by
  simp only [low, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton]

theorem mem_writes {x : ℕ} {p : Ports} {n : ℕ} :
    x ∈ writes p n ↔ x ∈ low ∨ (p.free ≤ x ∧ x < stop p n) := by
  rw [writes, Finset.mem_union, mem_rg, stop, cursor, base, Nat.add_assoc]

theorem space {p : Ports} (n : ℕ) (hi : 256 < p.free) :
    (writes p n).card = 22 + (n + leafCount n * n) := by
  have dis : Disjoint low (rg p.free (n + leafCount n*n)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rw [mem_low] at hx
    rw [mem_rg] at hy
    omega
  rw [writes, Finset.card_union_of_disjoint dis, show low.card = 22 by decide]
  simp [rg]

#print axioms text
#print axioms program
#print axioms ticks
#print axioms ticks_le
#print axioms space

end CVPRelease.TinyScan
