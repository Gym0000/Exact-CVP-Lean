import ExactCVP.ReleaseRectPortsLaunch

/-!
# Two nonempty signed inputs with opposite occurrences

The two tests differ only in whether the last occurrence is included.
All entries under test are before the independent passes. The dense
outputs, their positions, and the port bank begin with arbitrary words.
-/

namespace CVPRelease.RectPorts

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)
open RectSetup (Bank Ports Space Raw Payload)
open Split (IntTable)
open LabelMaterial (Pairs)
open Twice (Cleared Pair selectPairs keepRows)
open Spec (Coeff)
open DualDedup (rows payload advance finish)
open RecoverRows (Region)

namespace Boundary

open RectSetup.Boundary (cleared shift ys)
open RecoverRows.Boundary (caller)
open LabelMaterial (mids deltas idTable)
open DualDedup (kept)
open DedupPayload (group)

def src : Sources := ⟨265,267,268,269⟩
def X : IntTable 2 1 := ![![-3], ![1]]
def pairs (r : ℕ) : Pairs r 2 := fun i =>
  (if i.val < 2 then 0 else 1, if i.val % 2 = 0 then 0 else 1)

def mid (r : ℕ) := mids cleared X shift (pairs r)
def diff (r : ℕ) := deltas cleared X (pairs r)

theorem label (r : ℕ) : ∀ p ∈ group X (pairs r), Twice.label p.1 p.2 = 0 := by
  intro p hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  have same (a b : Fin 2) : Twice.label (X a) (X b) = 0 := by
    funext j
    fin_cases a <;> fin_cases b <;> fin_cases j <;> decide
  exact same _ _

theorem equal_kept :
    kept (mid 4) = [0,2,3] ∧ kept (diff 4) = [1,2,3] := by decide

theorem unequal_kept :
    kept (mid 3) = [0,2] ∧ kept (diff 3) = [0,1,2] := by decide

def input (r : ℕ) (old : ℕ → ℤ) : ℕ → ℤ
  | 22 => r
  | 165 | 174 | 178 | 210 => 1
  | 175 => 265
  | 176 => 267
  | 177 => 268
  | 179 => 269
  | 231 => 270
  | 232 => 274
  | 233 => 278
  | 234 => 300
  | 265 => -3
  | 266 => 1
  | 267 => 5
  | 268 => -2
  | 269 => 8
  | 270 => -10
  | 271 | 272 => -6
  | 273 => -2
  | 274 | 277 => 0
  | 275 => -4
  | 276 => 4
  | 278 | 279 | 280 | 283 => 0
  | 281 | 282 | 284 | 285 => 1
  | i => old i

noncomputable def start (r : ℕ) (old : ℕ → ℤ) : State :=
  caller (finish 300 r 1) (input r old)

theorem resident (r : ℕ) (old : ℕ → ℤ) :
    Resident src 300 cleared X ys.get shift (start r old).mem := by
  have hi : 300 ≤ finish 300 r 1 := by rw [DualDedup.finish_eq]; omega
  have read (i : ℕ) (h : i < 300) : (start r old).mem i = input r old i :=
    ite_eq_left (h.trans_le hi)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> constructor <;> decide
  · constructor <;> rw [read _ (by decide)] <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> rw [read _ (by decide)] <;> rfl
  · intro i j
    fin_cases i; fin_cases j; rw [read _ (by decide)]; rfl
  · intro i
    fin_cases i
    rw [read _ (by decide)]
    rfl
  · intro i j
    fin_cases i; fin_cases j; rw [read _ (by decide)]; rfl

theorem installed {r : ℕ} (small : r = 3 ∨ r = 4) (old : ℕ → ℤ) :
    DualDedup.Layout 270 274 278 300 r 1 ∧
    DualDedup.Input 270 274 278 300 (mid r) (diff r) (idTable (pairs r)) (start r old).mem := by
  refine ⟨?_, ?_, ?_, ?_, DedupPayload.ids_table.mp ?_⟩
  · constructor <;> constructor <;> omega
  · rcases small with rfl | rfl <;> constructor <;> rfl
  · rcases small with rfl | rfl <;> intro i j <;> fin_cases i <;> fin_cases j <;> rfl
  · rcases small with rfl | rfl <;> intro i j <;> fin_cases i <;> fin_cases j <;> rfl
  · rcases small with rfl | rfl <;> intro i <;> fin_cases i <;> exact ⟨rfl,rfl⟩

theorem positive {r : ℕ} (small : r = 3 ∨ r = 4) : 0 < (group X (pairs r)).length := by
  rw [group, List.length_ofFn]
  omega

end Boundary

#print axioms Boundary.label
#print axioms Boundary.equal_kept
#print axioms Boundary.unequal_kept
#print axioms Boundary.resident
#print axioms Boundary.installed

end CVPRelease.RectPorts
