import ExactCVP.ReleaseSVPBoost
import ExactCVP.ReleaseScoreRAM

/-!
# Returning storage for one decoded shot

The prologue initializes 20 through 23 and consumes one shot. Register 21
counts coordinates, 22 is the source cursor, and 23 starts at zero. A
positive flag branches to a load and a cursor increment. On rejection the
compiler's two-instruction transfer skips both, leaving 23 at zero. Both
arms reach the same store and take exactly three instructions.
-/

namespace CVPRelease.ShotStore

open LinftySVP.Algorithm (Memory Program bits)
open LinftySVP.Algorithm.Structured (fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SVPBoost (Reply)
open Edge (Log loopLog RowAt)

def initOps : Ops :=
  [.const ⟨20, by decide⟩ 1,
   .const ⟨23, by decide⟩ 0,
   .add ⟨21, by decide⟩ ⟨12, by decide⟩ ⟨23, by decide⟩,
   .add ⟨22, by decide⟩ ⟨13, by decide⟩ ⟨23, by decide⟩,
   .sub ⟨125, by decide⟩ ⟨125, by decide⟩ ⟨20, by decide⟩]

def readOps : Ops :=
  [.load ⟨23, by decide⟩ ⟨22, by decide⟩,
   .add ⟨22, by decide⟩ ⟨22, by decide⟩ ⟨20, by decide⟩]

def putOps : Ops :=
  [.store ⟨126, by decide⟩ ⟨23, by decide⟩,
   .add ⟨126, by decide⟩ ⟨126, by decide⟩ ⟨20, by decide⟩,
   .sub ⟨21, by decide⟩ ⟨21, by decide⟩ ⟨20, by decide⟩]

def guarded : Text := .ifPos ⟨2, by decide⟩ (block readOps) .skip
def body : Text := .seq guarded (block putOps)
def text : Text := .seq (block initOps) (.whilePos ⟨21, by decide⟩ body)
def code (pc : ℕ) : Program := fragment ctl (lowered text) pc

theorem coinFree : RSA.Machine.Primitives.coinFree (lowered text) = true := rfl
theorem size : (lowered text).size = 18 := rfl
theorem code_length (pc : ℕ) : (code pc).length = 18 := by
  rw [code, LinftySVP.Algorithm.Structured.fragment_length, size]

def ticks (n : ℕ) : ℕ := 5 + (n * (6 + 3) + 3)

theorem ticks_eq (n : ℕ) : ticks n = 9*n+8 := by unfold ticks; omega

def readWrites : Finset ℕ := {22, 23, 256}
def cellWrites (a : ℕ) : Finset ℕ := insert a (insert 21 (insert 126 readWrites))
def loopWrites (dest n : ℕ) : Finset ℕ := {21, 22, 23, 126, 256} ∪ rg dest n
def writes (dest n : ℕ) : Finset ℕ := insert 20 (insert 125 (loopWrites dest n))

theorem mem_cell {a b : ℕ} :
    a ∈ cellWrites b ↔ a = b ∨ a = 21 ∨ a = 126 ∨ a = 22 ∨ a = 23 ∨ a = 256 := by
  simp only [cellWrites, readWrites, Finset.mem_insert, Finset.mem_singleton]

theorem mem_loop {a dest n : ℕ} :
    a ∈ loopWrites dest n ↔ (21 ≤ a ∧ a ≤ 23) ∨ a = 126 ∨ a = 256 ∨
      (dest ≤ a ∧ a < dest+n) := by
  simp only [loopWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]
  omega

theorem mem_writes {a dest n : ℕ} :
    a ∈ writes dest n ↔ (20 ≤ a ∧ a ≤ 23) ∨ a = 125 ∨ a = 126 ∨ a = 256 ∨
      (dest ≤ a ∧ a < dest+n) := by
  simp only [writes, Finset.mem_insert, mem_loop]
  omega

theorem cell_sub {n : ℕ} (dest : ℕ) (i : Fin n) :
    cellWrites (dest+i.val) ⊆ loopWrites dest n := by
  intro a ha
  rw [mem_cell] at ha
  rw [mem_loop]
  omega

/-- The exclusive endpoint of the source may equal the bank base. -/
structure Layout (F d dest n : ℕ) : Prop where
  high : 258 ≤ dest
  sep : dest+n ≤ d
  room : d+n ≤ F

variable {n F d dest l w : ℕ} {m : Memory} {r : Reply n}

theorem Layout.control (h : Layout F d dest n) : ctl < F := by
  have := h.high
  have := h.sep
  have := h.room
  change 256 < F
  omega

def flag : Reply n → ℤ
  | none => 0
  | some _ => 1

/-- No condition is imposed on any decoded cell when the flag is zero. -/
structure Reading (d : ℕ) (r : Reply n) (m : Memory) : Prop where
  bit : m 2 = flag r
  cells : ∀ z, r = some z → RowAt m d z

structure Entry (d dest l : ℕ) (r : Reply n) (m : Memory) : Prop extends Reading d r m where
  rank : m 12 = (n : ℤ)
  src : m 13 = (d : ℤ)
  left : m 125 = (l : ℤ)
  ptr : m 126 = (dest : ℤ)
  pos : 0 < l

/-- Only the selected payload needs to fit the operand budget. -/
def Fits (w : ℕ) (r : Reply n) : Prop := ∀ i : Fin n, bits (r.getD 0 i) ≤ w

theorem fits_none (n w : ℕ) : Fits w (none : Reply n) := fun _ => Nat.zero_le _

structure Stored (d dest l : ℕ) (r : Reply n) (m : Memory) : Prop extends Reading d r m where
  row : RowAt m dest (r.getD 0)
  left : m 125 = ((l-1 : ℕ) : ℤ)
  ptr : m 126 = ((dest+n : ℕ) : ℤ)

/-- Each log position certifies the effective access at one real host tick. -/
def readLog (d : ℕ) (r : Reply n) (i : Fin n) : Log :=
  [none, r.map (fun z => .read (d+i.val) (z i)), none]

def cellLog (d dest : ℕ) (r : Reply n) (i : Fin n) : Log :=
  readLog d r i ++ [some (.write (dest+i.val) (r.getD 0 i)), none, none]

def accessLog (d dest : ℕ) (r : Reply n) : Log :=
  [none, none, none, none, none] ++ loopLog (fun i => cellLog d dest r i.rev) n le_rfl

theorem accessLog_length (d dest : ℕ) (r : Reply n) : (accessLog d dest r).length = ticks n := by
  rw [accessLog, List.length_append, Edge.loopLog_length (ticks := 6) (fun _ => rfl)]
  rfl

end CVPRelease.ShotStore
