import ExactCVP.ReleaseBucketOrder
import ExactCVP.ReleaseLabelMaterial

/-!
# A single backward pass over signed rows

The program multiplies the two dimensions before entering its only loop.
A zero product takes just the initialization and the failed guard, regardless
of the other dimension. There is no prepass to clear any region.
-/

namespace CVPRelease.ParityRows

open LinftySVP.Algorithm (Memory addressBits bits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives (coinFree)
open Edge (TableAt FitsTable ExactRun)
open Split (IntTable)
open Pilot

open B.HashRAM (work in_work ctrl_work)

/-- Compute the flat length in 20. The only constants are one and two. -/
def initOps : Ops :=
  [.mul ⟨20, by decide⟩ ⟨100, by decide⟩ ⟨101, by decide⟩,
   .const ⟨21, by decide⟩ 1, .const ⟨22, by decide⟩ 2]

/-- Predecrement, read the signed word, take its Euclidean residue,
then write the pilot's tag at the same flat offset. -/
def cellOps : Ops :=
  [.sub ⟨20, by decide⟩ ⟨20, by decide⟩ ⟨21, by decide⟩,
   .add ⟨23, by decide⟩ ⟨103, by decide⟩ ⟨20, by decide⟩,
   .load ⟨23, by decide⟩ ⟨23, by decide⟩,
   .emod ⟨23, by decide⟩ ⟨23, by decide⟩ ⟨22, by decide⟩,
   .add ⟨23, by decide⟩ ⟨23, by decide⟩ ⟨21, by decide⟩,
   .add ⟨24, by decide⟩ ⟨208, by decide⟩ ⟨20, by decide⟩,
   .store ⟨24, by decide⟩ ⟨23, by decide⟩]

def parityText : Text :=
  .seq (block initOps) (.whilePos ⟨20, by decide⟩ (block cellOps))

def parityProgram (pc : ℕ) : Program := fragment ctl (lowered parityText) pc

theorem parity_clean : coinFree (lowered parityText) = true := rfl
theorem parity_size : (lowered parityText).size = 15 := rfl
theorem program_length (pc : ℕ) : (parityProgram pc).length = 15 := by
  rw [parityProgram, LinftySVP.Algorithm.Structured.fragment_length, parity_size]

def ticks (u n : ℕ) := 3 + (u*n*(7+3)+3)
def writes (xp u n : ℕ) := work 25 ∪ rg xp (u*n)

theorem rate (u n : ℕ) : ticks u n = 6 + 10*(u*n) := by
  unfold ticks
  omega

theorem mem_writes {a xp u n : ℕ} : a ∈ writes xp u n ↔
    ((20 ≤ a ∧ a < 25) ∨ a = 256) ∨ xp ≤ a ∧ a < xp + u*n := by
  rw [writes, Finset.mem_union, in_work, mem_rg]

theorem writes_card {xp : ℕ} (high : 256 < xp) (u n : ℕ) :
    (writes xp u n).card = 6 + u*n := by
  have sep : Disjoint (work 25) (rg xp (u*n)) := by
    apply Finset.disjoint_left.mpr
    simp only [in_work, mem_rg]
    intro i hs hd
    omega
  rw [writes, Finset.card_union_of_disjoint sep, show (work 25).card = 6 by decide]
  simp [rg]

/-- Data width for a caller that does not bound either dimension by its
address limit. This matters when the rectangle is empty. -/
def width (u n w : ℕ) := max (max u.size n.size) w
def window (H u n w : ℕ) : Window := ⟨258, H, width u n w, by decide⟩

def bitCost (H L u n w : ℕ) :=
  let a := (max H L).size
  (1 + 3*a + (width u n w + a + 3)^2) * (6 + 10*(u*n))

theorem cost_eq (H L u n w : ℕ) :
    (window H u n w).unit L * ticks u n = bitCost H L u n w := by
  rw [MatVec.price_eq, rate]
  rfl

/-- The charge counts the guard, back edge and final exit. -/
theorem cost_bound (H L u n w : ℕ) :
    bitCost H L u n w ≤
      (u*n+1) * (10 * (1 + 3*(max H L).size +
        (u.size + n.size + w + (max H L).size + 3)^2)) := by
  unfold bitCost
  dsimp only
  rw [Nat.mul_comm (u*n+1)]
  rw [Nat.mul_comm 10 (1 + _ + _)]
  have le : width u n w ≤ u.size+n.size+w := by unfold width; omega
  have h : 6+10*(u*n) ≤ 10*(u*n+1) := by omega
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) 2) _) h

variable {u n b xp w : ℕ} {W : Window} {s z : Memory} {X : IntTable u n}

/-- Both buffers lie above control, fit up to their exclusive ends,
and may occur in either order. -/
structure Layout (W : Window) (b xp u n : ℕ) : Prop where
  src : LabelMaterial.Buffer W b (u*n)
  dst : LabelMaterial.Buffer W xp (u*n)
  free : Disjoint (rg b (u*n)) (rg xp (u*n))

/-- These four words and the signed source are the entire data interface. -/
structure Entry (b xp : ℕ) (X : IntTable u n) (s : Memory) : Prop where
  rows : s 100 = (u : ℤ)
  columns : s 101 = (n : ℤ)
  source : s 103 = (b : ℤ)
  dest : s 208 = (xp : ℤ)
  data : TableAt s b X

def parities (X : IntTable u n) : Fin u → Fin n → Bool :=
  fun i => BucketOrder.parity (X i)

theorem tag_eq (x : ℤ) : B.tag (decide (x % 2 = 1)) = x % 2 + 1 := by
  by_cases h : x % 2 = 1
  · simp [B.tag, h]
  · have he : x % 2 = 0 := by omega
    simp [B.tag, he]

#print axioms initOps
#print axioms cellOps
#print axioms parityText
#print axioms parityProgram
#print axioms parities
#print axioms ticks
#print axioms writes
#print axioms parity_clean
#print axioms parity_size
#print axioms cost_eq
#print axioms cost_bound
#print axioms tag_eq

end CVPRelease.ParityRows
