import ExactCVP.ReleaseTinyGS

/-! # Replaying the size reduction pass with its full integer certificate -/

namespace CVPRelease.Tiny

open Spec CVPBase

variable {m n : ℕ} (A : Basis m n)

def reducePrefix (g : Table m n) :
    (k : ℕ) → k ≤ n → (Fin m → ℚ) → (Fin m → ℚ) × Coeff n
  | 0, _, x => (x, fun _ => 0)
  | k+1, hk, x =>
    let j : Fin n := ⟨k, hk⟩
    let a := roundQ (coordQ g j x)
    let values := List.ofFn fun r => subQ (x r) (mulQ (integerQ a) (A r j))
    let y := fun (r : Fin m) => lookup zeroQ r.val values
    let p := reducePrefix g k (Nat.le_of_lt hk) y
    (p.1, fun i => p.2 i + if i = j then a else 0)

theorem reducePrefix_eq (k : ℕ) (hk : k ≤ n) (x : Fin m → ℚ) :
    reducePrefix A (table A) k hk x = reduceByPrefix A k hk x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [reducePrefix, roundQ_eq, coordQ_eq, lookup_ofFn, subQ_eq, mulQ_eq, integerQ_eq,
      ih, reduceByPrefix]
    congr 1
    funext i
    rw [Pi.add_apply, Pi.single_apply]
    rfl

def unitEntry (i j : Fin n) : ℤ := if i = j then 1 else 0

def start : LLLState m n := ⟨A, unitEntry, 0⟩

theorem start_eq : start A = LLLState.initial A := by
  have he : unitEntry = (1 : Change n) := by
    ext i j
    rw [Matrix.one_apply, unitEntry]
  rw [start, he]
  rfl

def pass : Basis m n × Change n :=
  let g := table A
  let data := List.ofFn fun (j : Fin n) =>
    reducePrefix A g j.val (Nat.le_of_lt j.isLt) (col A j)
  let p := fun (j : Fin n) => lookup ((fun _ => zeroQ), (fun _ => (0 : ℤ))) j.val data
  (fun r j => (p j).1 r,
   fun i j => unitEntry i j - (p j).2 i)

theorem pass_eq : pass A = lllReducePass A := by
  apply Prod.ext
  · rw [lllReducePass_basis]
    simp only [pass, lookup_ofFn, reducePrefix_eq]
    rfl
  · ext i j
    simp only [pass, lookup_ofFn, reducePrefix_eq, lllReducePass, sizeReduceData_coeff]
    rfl

def compose (U V : Change n) : Change n :=
  fun i j => push U (fun k => V k j) i

theorem compose_eq (U V : Change n) : compose U V = U * V := by
  ext i j
  simp only [compose, push_eq]
  rfl

def cacheState (s : LLLState m n) : LLLState m n :=
  let b := List.ofFn fun i => List.ofFn (s.basis i)
  let u := List.ofFn fun i => List.ofFn (s.change i)
  ⟨fun i j => lookup zeroQ j.val (lookup [] i.val b),
   fun i j => lookup 0 j.val (lookup [] i.val u), s.swaps⟩

theorem cacheState_eq (s : LLLState m n) : cacheState s = s := by
  simp only [cacheState, lookup_ofFn]

def reduceState (s : LLLState m n) : LLLState m n :=
  let p := pass s.basis
  cacheState ⟨p.1, compose s.change p.2, s.swaps⟩

theorem reduceState_eq (s : LLLState m n) : reduceState s = s.reduce := by
  simp only [reduceState, cacheState_eq, pass_eq, LLLState.reduce, compose_eq, materializeChange_eq]

def swapIndex (i j k : Fin n) := if k = i then j else if k = j then i else k

def exchange (s : LLLState m n) (i j : Fin n) : LLLState m n :=
  ⟨fun r k => s.basis r (swapIndex i j k),
   fun r k => s.change r (swapIndex i j k), s.swaps + 1⟩

theorem exchange_eq (s : LLLState m n) (i j : Fin n) : exchange s i j = s.exchange i j := by
  have he : swapIndex i j = ⇑(Equiv.swap i j) := funext fun k => (Equiv.swap_apply_def i j k).symm
  rw [exchange, he]
  rfl

#print axioms start
#print axioms reduceState
#print axioms exchange

end CVPRelease.Tiny

