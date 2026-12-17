import ExactCVP.ReleaseScoreFold
import ExactCVP.ReleaseOnlineLimit
import ExactCVP.ReleaseGroupWinner
import ExactCVP.ReleaseGridOrder
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseFlagStage

/-!
# Register adapters for the outer trial scan

The incoming pointer in 217 must be consumed before the incumbent is
installed there. Register 209 holds the caller's signed 220 across the
score call. The present flag in 215 supplies the multiplier for every
copy in the update. The FINISH fragment uses the winning flag in 169.
-/
namespace CVPRelease.TurnWinner

open LinftySVP.Algorithm (Memory Program)
open LinftySVP.Algorithm.Structured (At fragment fragment_length SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScoreFold (Reply Row updateText updateWrites updateTicks updateLog)
open Spec (Basis)

/-- This block has no input operands, even at a dirty entry. -/
def initOps : Ops :=
  [.const ⟨169, by decide⟩ 0, .const ⟨170, by decide⟩ 0, .const ⟨171, by decide⟩ 0]

def headerOps : Ops :=
  [.const ⟨215, by decide⟩ 1,
   .mul ⟨209, by decide⟩ ⟨220, by decide⟩ ⟨215, by decide⟩,
   .mul ⟨214, by decide⟩ ⟨217, by decide⟩ ⟨215, by decide⟩,
   .mul ⟨210, by decide⟩ ⟨165, by decide⟩ ⟨215, by decide⟩,
   .mul ⟨211, by decide⟩ ⟨166, by decide⟩ ⟨215, by decide⟩,
   .mul ⟨212, by decide⟩ ⟨167, by decide⟩ ⟨215, by decide⟩,
   .mul ⟨213, by decide⟩ ⟨168, by decide⟩ ⟨215, by decide⟩,
   .mul ⟨216, by decide⟩ ⟨169, by decide⟩ ⟨215, by decide⟩,
   .mul ⟨217, by decide⟩ ⟨170, by decide⟩ ⟨215, by decide⟩,
   .mul ⟨218, by decide⟩ ⟨171, by decide⟩ ⟨215, by decide⟩]

def commitOps : Ops :=
  [.mul ⟨169, by decide⟩ ⟨216, by decide⟩ ⟨215, by decide⟩,
   .mul ⟨170, by decide⟩ ⟨217, by decide⟩ ⟨215, by decide⟩,
   .mul ⟨171, by decide⟩ ⟨218, by decide⟩ ⟨215, by decide⟩,
   .mul ⟨212, by decide⟩ ⟨225, by decide⟩ ⟨215, by decide⟩,
   .mul ⟨220, by decide⟩ ⟨209, by decide⟩ ⟨215, by decide⟩]

def finishOps : Ops :=
  [.mul ⟨202, by decide⟩ ⟨170, by decide⟩ ⟨169, by decide⟩,
   .mul ⟨204, by decide⟩ ⟨212, by decide⟩ ⟨169, by decide⟩]

def initText : Text := block initOps
def text : Text := .seq (.seq (block headerOps) updateText) (block commitOps)
def finishText : Text := block finishOps

def initCode (pc : ℕ) : Program := fragment ctl (lowered initText) pc
def code (pc : ℕ) : Program := fragment ctl (lowered text) pc
def finishCode (pc : ℕ) : Program := fragment ctl (lowered finishText) pc

theorem clean : coinFree (lowered initText) = true ∧ coinFree (lowered text) = true ∧
    coinFree (lowered finishText) = true := ⟨rfl,rfl,rfl⟩

theorem init_length (pc : ℕ) : (initCode pc).length = 3 := by rw [initCode,fragment_length]; rfl
theorem code_length (pc : ℕ) : (code pc).length = 63 := by rw [code,fragment_length]; rfl
theorem finish_length (pc : ℕ) : (finishCode pc).length = 2 := by
  rw [finishCode,fragment_length]; rfl

theorem placement (before after : Program) (f : ℕ → Program) :
    At (before ++ f before.length ++ after) before.length (f before.length) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem update_at {P : Program} {pc : ℕ} (here : At P pc (code pc)) :
    At P (pc+10) (ScoreFold.updateProgram (pc+10)) :=
  here.first.second

def initWrites : Finset ℕ := rg 169 3
def headerWrites : Finset ℕ := rg 209 10
def commitWrites : Finset ℕ := initWrites ∪ {212,220}
def finishWrites : Finset ℕ := {202,204}
def writes : Finset ℕ := (headerWrites ∪ updateWrites) ∪ commitWrites

theorem mem_writes {i : ℕ} : i ∈ writes ↔
    (20 ≤ i ∧ i < 30) ∨ (169 ≤ i ∧ i ≤ 171) ∨ i = 202 ∨
    (209 ≤ i ∧ i ≤ 220) ∨ i = 256 := by
  simp only [writes,headerWrites,commitWrites,initWrites,Finset.mem_union,Finset.mem_insert,
    Finset.mem_singleton,mem_rg,ScoreFold.mem_updateWrites]
  omega

theorem space : writes.card = 27 := by decide

variable {s u : Memory} {m n : ℕ}

theorem bank (fr : SameOutside writes s u) (i : ℕ) (lo : 100 ≤ i) (hi : i < 200)
    (other : i < 169 ∨ 171 < i) : u i = s i := fr i (by rw [mem_writes]; omega)

theorem upper (fr : SameOutside writes s u) (i : ℕ) (lo : 221 ≤ i) (hi : i < 256) :
    u i = s i := fr i (by rw [mem_writes]; omega)

theorem high (fr : SameOutside writes s u) (i : ℕ) (lo : 257 ≤ i) :
    u i = s i := fr i (by rw [mem_writes]; omega)

def ticks (m : ℕ) (old : Reply n) (z : Row n) := 10 + updateTicks m old (some z) + 5

theorem ticks_empty (m : ℕ) (z : Row n) :
    ticks m none z = m * (10*n + 17) + 30 := by
  rw [ticks,(ScoreFold.update_counts m none z z).2.1,(ScoreRAM.score_rate m n).1]
  omega

theorem ticks_present (m : ℕ) (x z : Row n) :
    ticks m (some x) z = m * (10*n + 17) + 29 := by
  rw [ticks,(ScoreFold.update_counts m none x z).2.2,(ScoreRAM.score_rate m n).1]
  omega

theorem ticks_le (m : ℕ) (old : Reply n) (z : Row n) :
    ticks m old z ≤ m * (10*n + 17) + 30 := by
  cases old with
  | none => exact (ticks_empty m z).le
  | some x => rw [ticks_present]; omega

def accesses (p q : ℕ) (B : Basis m n) (t : Fin m → ℚ) (old : Reply n) (z : Row n) :
    Edge.Log :=
  (List.replicate 10 none ++ updateLog p q B t old (some z)) ++ List.replicate 5 none

theorem no_stores (p q : ℕ) (B : Basis m n) (t : Fin m → ℚ) (old : Reply n) (z : Row n) :
    ScoreRAM.stores (accesses p q B t old z) = [] := by
  rw [accesses,ScoreRAM.stores_append,ScoreRAM.stores_append,ScoreFold.update_no_stores]
  rfl

#print axioms initOps
#print axioms headerOps
#print axioms commitOps
#print axioms finishOps
#print axioms initText
#print axioms text
#print axioms finishText
#print axioms initCode
#print axioms code
#print axioms finishCode
#print axioms update_at
#print axioms mem_writes
#print axioms ticks_le
#print axioms no_stores

end CVPRelease.TurnWinner
