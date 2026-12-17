import Mathlib

/-!
# Direct indexed choice with repeated keys

Three integer arrays hold a one-based last ID, a zero-based winning ID
and its minimum score. Only the first of those arrays needs initialization,
and only at keys that occur. No pass over the key space is required.
-/
namespace CVPRelease.Winners

variable {u : ℕ} (key : Fin u → ℕ) (score : Fin u → ℤ)

structure Cell (u : ℕ) where
  last : Fin u
  winner : Fin u

abbrev Store (u : ℕ) := ℕ → Option (Cell u)

def fresh (i : Fin u) : Cell u := ⟨i,i⟩

def revise (i : Fin u) : Option (Cell u) → Cell u
  | none => fresh i
  | some c => ⟨i, if score i < score c.winner then i else c.winner⟩

def visit (s : Store u) (i : Fin u) : Store u := fun k =>
  if k = key i then some (revise score i (s k)) else s k

def initial (u : ℕ) : Store u := fun _ => none

def scan (xs : List (Fin u)) : Store u := xs.foldl (visit key score) (initial u)

def pick (s : Store u) (i : Fin u) : Option (Fin u × Fin u) :=
  match s (key i) with
  | none => none
  | some c => if i = c.last then some (i,c.winner) else none

def pairs : List (Fin u × Fin u) :=
  let ids := List.finRange u
  ids.filterMap (pick key (scan key score ids))

def ids : List (Fin u) := (pairs key score).map Prod.snd

theorem scan_empty : scan key score [] = initial u := rfl

theorem scan_snoc (xs : List (Fin u)) (i : Fin u) :
    scan key score (xs ++ [i]) = visit key score (scan key score xs) i := by
  rw [scan,List.foldl_append]; rfl

theorem scan_hit (xs : List (Fin u)) (i : Fin u) :
    scan key score (xs ++ [i]) (key i) = some (revise score i (scan key score xs (key i))) := by
  rw [scan_snoc,visit,ite_eq_left rfl]

theorem scan_miss (xs : List (Fin u)) (i : Fin u) (k : ℕ) (hne : k ≠ key i) :
    scan key score (xs ++ [i]) k = scan key score xs k := by
  rw [scan_snoc,visit,ite_eq_right hne]

#print axioms visit
#print axioms scan
#print axioms pairs
#print axioms ids
end CVPRelease.Winners
