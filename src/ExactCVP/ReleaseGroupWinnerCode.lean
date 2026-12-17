import ExactCVP.ReleaseOnlineKeys
import ExactCVP.ReleaseScoreFold
import ExactCVP.ReleaseFlagStage

/-!
# Returning tail for a group with a present rectangle answer

The caller has already paid for the rectangle. Its row pointer is in 214.
The first instruction supplies a fresh multiplier for every copy, including
the stores after the score calculation. The caller owns the loop branch.
-/

namespace CVPRelease.GroupWinner

open LinftySVP.Algorithm (Memory Program)
open LinftySVP.Algorithm.Structured (At fragment fragment_length SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScoreFold (Reply Row updateText updateWrites updateTicks updateLog)
open Spec (Basis)

/-- Set the present flag first. The scorer takes 214 directly. -/
def headerOps : Ops :=
  [.const ⟨215, by decide⟩ 1,
   .mul ⟨210, by decide⟩ ⟨165, by decide⟩ ⟨215, by decide⟩,
   .mul ⟨211, by decide⟩ ⟨174, by decide⟩ ⟨215, by decide⟩,
   .mul ⟨212, by decide⟩ ⟨181, by decide⟩ ⟨215, by decide⟩,
   .mul ⟨213, by decide⟩ ⟨182, by decide⟩ ⟨215, by decide⟩,
   .mul ⟨216, by decide⟩ ⟨183, by decide⟩ ⟨215, by decide⟩,
   .mul ⟨217, by decide⟩ ⟨184, by decide⟩ ⟨215, by decide⟩,
   .mul ⟨218, by decide⟩ ⟨185, by decide⟩ ⟨215, by decide⟩]

/-- Commit the flag, physical pointer and cleared key together. -/
def saveOps : Ops :=
  [.mul ⟨183, by decide⟩ ⟨216, by decide⟩ ⟨215, by decide⟩,
   .mul ⟨184, by decide⟩ ⟨217, by decide⟩ ⟨215, by decide⟩,
   .mul ⟨185, by decide⟩ ⟨218, by decide⟩ ⟨215, by decide⟩]

/-- Publish the clean frontier, advance both counters and restore the
three arguments for the following group. -/
def finishOps : Ops :=
  [.mul ⟨173, by decide⟩ ⟨111, by decide⟩ ⟨215, by decide⟩,
   .add ⟨172, by decide⟩ ⟨172, by decide⟩ ⟨215, by decide⟩,
   .sub ⟨186, by decide⟩ ⟨186, by decide⟩ ⟨215, by decide⟩,
   .mul ⟨132, by decide⟩ ⟨174, by decide⟩ ⟨215, by decide⟩,
   .mul ⟨133, by decide⟩ ⟨188, by decide⟩ ⟨215, by decide⟩,
   .mul ⟨134, by decide⟩ ⟨178, by decide⟩ ⟨215, by decide⟩]

def text : Text :=
  .seq (.seq (block headerOps) updateText) (.seq (block saveOps) (block finishOps))

def code (pc : ℕ) : Program := fragment ctl (lowered text) pc

/-- Standalone image. The live return is at the halt instruction, before it runs. -/
def program : Program := code 0 ++ [.halt]

theorem clean : coinFree (lowered text) = true := rfl
theorem text_size : (lowered text).size = 65 := rfl
theorem code_length (pc : ℕ) : (code pc).length = 65 := by
  rw [code, fragment_length, text_size]

theorem placement (before after : Program) :
    At (before ++ code before.length ++ after) before.length (code before.length) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem program_at : At program 0 (code 0) := placement [] [.halt]

theorem program_halt : program[65]? = some .halt := by
  rw [program, List.getElem?_append_right (code_length 0).le, code_length]
  rfl

def headerWrites : Finset ℕ := rg 210 4 ∪ rg 215 4
def saveWrites : Finset ℕ := rg 183 3
def finishWrites : Finset ℕ := rg 132 3 ∪ {172,173,186}
def writes : Finset ℕ := (headerWrites ∪ updateWrites) ∪ (saveWrites ∪ finishWrites)

theorem mem_writes {a : ℕ} : a ∈ writes ↔
    (20 ≤ a ∧ a < 30) ∨ (132 ≤ a ∧ a < 135) ∨ a = 172 ∨ a = 173 ∨
    (183 ≤ a ∧ a ≤ 186) ∨ a = 202 ∨ (210 ≤ a ∧ a ≤ 213) ∨
    (215 ≤ a ∧ a ≤ 220) ∨ a = 256 := by
  simp only [writes, headerWrites, saveWrites, finishWrites, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton, mem_rg, ScoreFold.mem_updateWrites]
  omega

theorem space : writes.card = 31 := by decide

variable {s u : Memory}

theorem high (fr : SameOutside writes s u) (a : ℕ) (ha : 257 ≤ a) : u a = s a :=
  fr a (by rw [mem_writes]; omega)

theorem bank (fr : SameOutside writes s u) (a : ℕ) (lo : 135 ≤ a) (hi : a < 200)
    (index : a ≠ 172) (frontier : a ≠ 173) (cache : a < 183 ∨ 186 < a) :
    u a = s a := fr a (by rw [mem_writes]; omega)

variable {m n : ℕ}

/-- Exact dynamic count. Only the incumbent flag affects the fixed overhead. -/
def ticks (m : ℕ) (old : Reply n) (z : Row n) :=
  (8 + updateTicks m old (some z)) + (3 + 6)

theorem ticks_empty (m : ℕ) (z : Row n) :
    ticks m none z = m * (10*n + 17) + 32 := by
  rw [ticks, (ScoreFold.update_counts m none z z).2.1, (ScoreRAM.score_rate m n).1]
  omega

theorem ticks_present (m : ℕ) (x z : Row n) :
    ticks m (some x) z = m * (10*n + 17) + 31 := by
  rw [ticks, (ScoreFold.update_counts m none x z).2.2, (ScoreRAM.score_rate m n).1]
  omega

theorem ticks_le (m : ℕ) (old : Reply n) (z : Row n) :
    ticks m old z ≤ m * (10*n + 17) + 32 := by
  cases old with
  | none => exact (ticks_empty m z).le
  | some x => rw [ticks_present]; omega

def accesses (p q : ℕ) (B : Basis m n) (t : Fin m → ℚ) (old : Reply n) (z : Row n) :
    Edge.Log :=
  (List.replicate 8 none ++ updateLog p q B t old (some z)) ++
    (List.replicate 3 none ++ List.replicate 6 none)

theorem no_stores (p q : ℕ) (B : Basis m n) (t : Fin m → ℚ) (old : Reply n) (z : Row n) :
    ScoreRAM.stores (accesses p q B t old z) = [] := by
  rw [accesses, ScoreRAM.stores_append, ScoreRAM.stores_append, ScoreFold.update_no_stores]
  rfl

#print axioms headerOps
#print axioms saveOps
#print axioms finishOps
#print axioms text
#print axioms code
#print axioms program
#print axioms placement
#print axioms program_halt
#print axioms mem_writes
#print axioms ticks_le
#print axioms no_stores

end CVPRelease.GroupWinner
