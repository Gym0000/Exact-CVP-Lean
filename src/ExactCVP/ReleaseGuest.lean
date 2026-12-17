import LinftySVP.Algorithm.Specification
import LinftySVP.Algorithm.SpaceFromTime
import Mathlib.Tactic

/-!
# An ABI for embedding arbitrary closed programs

A single invocation borrows the zero part of host memory above base F.
Guest cell a occupies F+2a. After each guest write, a log cell stores
the physical destination address. An ambient caller keeps its own data
strictly below F. No guest address or word-width bound is imposed.
-/
namespace CVPRelease.Guest

open LinftySVP.Algorithm

def data (F a : ℕ) : ℕ := F + 2*a
def slot (F j : ℕ) : ℕ := F + 2*j + 1

/-- `xs` lists logical destinations in chronological order, with repetitions. -/
structure Image (F : ℕ) (g : Memory) (xs : List ℕ) (m : Memory) : Prop where
  values : ∀ a, m (data F a) = g a
  journal : ∀ j, m (slot F j) = (xs[j]?.map fun a => (data F a : ℤ)).getD 0
  covered : ∀ a, g a ≠ 0 → a ∈ xs

def Clean (F : ℕ) (m : Memory) : Prop := ∀ a ≥ F, m a = 0

/-- The caller may own all cells outside this temporary bank and below F. -/
def Frame (F : ℕ) (m u : Memory) : Prop :=
  ∀ a < F, (a < 220 ∨ 240 ≤ a) → u a = m a

noncomputable def appendWrite (F : ℕ) (xs : List ℕ) (m : Memory) (a : ℕ) (v : ℤ) : Memory :=
  (m.update (data F a) v).update (slot F xs.length) (data F a)

/-- Bit potential for later cleanup. Every occurrence is charged. -/
def logBits (F : ℕ) (xs : List ℕ) : ℕ :=
  (xs.map fun a => addressBits (data F a) + 1).sum

/-- Register 220 holds F, 221 the journal length, 222 the constant one,
223 the physical destination, 224 the new value, 225 a scratch address. -/
def logWrite : Program :=
  [.store 223 224, .add 225 221 221, .add 225 225 220, .add 225 225 222,
   .store 225 223, .add 221 221 222]

def Regs (F len : ℕ) (m : Memory) : Prop :=
  m 220 = F ∧ m 221 = len ∧ m 222 = 1

/-- Consecutive code with absolute jump targets, including nonzero placement. -/
def Placed (P : Program) (pc : ℕ) (code : Program) : Prop :=
  ∀ i : ℕ, i < code.length → P[pc+i]? = code[i]?

theorem data_slot_ne (F a j : ℕ) : data F a ≠ slot F j := by
  unfold data slot
  omega

theorem partition (F a : ℕ) (h : F ≤ a) :
    a = data F ((a-F)/2) ∨ a = slot F ((a-F)/2) := by
  unfold data slot
  omega

theorem Frame.trans {F : ℕ} {m u v : Memory} (hu : Frame F m u) (hv : Frame F u v) :
    Frame F m v := fun i hi h => (hv i hi h).trans (hu i hi h)

theorem clean_empty {F : ℕ} {m : Memory} (h : Clean F m) : Image F 0 [] m where
  values a := by rw [h _ (by unfold data; omega)]; rfl
  journal j := by rw [h _ (by unfold slot; omega)]; simp
  covered a ha := False.elim (ha rfl)

end CVPRelease.Guest
