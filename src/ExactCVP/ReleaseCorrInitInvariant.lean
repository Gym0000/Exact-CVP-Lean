import ExactCVP.ReleaseCorrInitBounds

/-!
# Sharpening the caller's write bound

The existing correction contract gives an upper bound on every store.
To exclude the earlier high buffers as well, we track the four indirect
stores of the placed 120-instruction loop. Only the two saved pointers
used to form destinations need a lower bound. No score or coefficient
value is restricted by this argument.
-/

namespace CVPRelease.CorrInit

open LinftySVP.Algorithm (Program Memory Instr)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)

namespace Frame

variable {e b N j k : ℕ} {u : Memory} {i : Instr} {q r : Program}

/-- Exclude the saved descriptors, both table registers, and the gap
between the register bank and the score table. -/
def Allowed (b N a : ℕ) : Prop :=
  (a < 30 ∧ a ≠ 26 ∧ a ≠ 27) ∨ (b ≤ a ∧ (a < b+N ∨ b+N+8 ≤ a))

structure Core (b N : ℕ) (u : Memory) : Prop where
  low : 30 ≤ b
  table : u 26 = ↑b
  count : u 27 = ↑N
  coeff : (↑(b+N+8) : ℤ) ≤ u (b+N+4)
  point : (↑(b+N+8) : ℤ) ≤ u (b+N+6)

theorem Core.next (h : Core b N u) (pc : ℕ)
    (ok : ∀ a, writeTarget u i = some a → Allowed b N a) :
    Core b N (i.exec pc u).2 := by
  have low := h.low
  have same (a : ℕ) (ha : ¬Allowed b N a) : (i.exec pc u).2 a = u a := by
    have ne : writeTarget u i ≠ some a := fun eq => ha (ok a eq)
    cases i <;> simp [writeTarget, FasterSVP.RAM.Instr.exec, Finsupp.update_apply] at ne ⊢
    all_goals exact fun _ => by omega
  refine ⟨low, (same 26 ?_).trans h.table, (same 27 ?_).trans h.count,
    h.coeff.trans_eq (same _ ?_).symm, h.point.trans_eq (same _ ?_).symm⟩
  all_goals unfold Allowed; omega

/-- Before the batch, the gate addresses the fuel and the generator
predecrements a positive counter before addressing a candidate. -/
def initial (b N j : ℕ) (u : Memory) : Prop :=
  (↑(b+N+8) : ℤ) ≤ u 22 ∧
  (if 1 ≤ j ∧ j ≤ 2 then u 4 = ↑(b+N) else True) ∧
  (if j = 2 then u 5 = 8 else True) ∧
  (if 3 ≤ j ∧ j ≤ 9 then u 4 = ↑(b+N+8) else True) ∧
  (if 12 ≤ j then u 1 = 1 else True) ∧
  (if j = 14 then 0 < u 0 else True) ∧
  (if 15 ≤ j ∧ j ≤ 22 then 0 ≤ u 0 else True) ∧
  (if j = 23 then (↑(b+N+8) : ℤ) ≤ u 7 else True)

/-- The score cursor and remaining row count sum to the start of the
descriptor except between the increment and decrement. -/
def batch (b N j : ℕ) (u : Memory) : Prop :=
  (if 26 ≤ j then u 28 = 1 else True) ∧
  (if j = 27 ∨ j = 28 then u 29 = 0 else True) ∧
  (if j = 28 then u 17 = ↑b else True) ∧
  (if j ≥ 29 then (b : ℤ) ≤ u 17 ∧
    u 17 + u 24 = ↑(b+N) + (if j = 67 ∨ j = 68 then 1 else 0) else True) ∧
  (if 31 ≤ j ∧ j ≤ 65 then 0 < u 24 else True)

/-- Track the restore cursor through the two saved pointers, then the
commit countdown and the point destination at the store. -/
def finalPhase (b N j : ℕ) (u : Memory) : Prop :=
  (if 90 ≤ j ∧ j ≤ 103 then u 4 = ↑(b+N+(j-91)/2) else True) ∧
  (if 91 ≤ j ∧ j ≤ 102 then u 5 = 1 else True) ∧
  (if 100 ≤ j then (↑(b+N+8) : ℤ) ≤ u 22 else True) ∧
  (if 104 ≤ j then (↑(b+N+8) : ℤ) ≤ u 24 else True) ∧
  (if 107 ≤ j then u 1 = 1 else True) ∧
  (if j = 113 then 0 < u 0 else True) ∧
  (if 114 ≤ j ∧ j ≤ 116 then 0 ≤ u 0 else True) ∧
  (if j = 117 then (↑(b+N+8) : ℤ) ≤ u 6 else True)

def Inv (b N j : ℕ) (u : Memory) : Prop :=
  if j < 25 then initial b N j u else if j < 70 then batch b N j u else
  if j < 90 then True else if j < 120 then finalPhase b N j u else True

/-- One verification condition for the instruction at relative offset j. -/
def Valid (e b N j : ℕ) (i : Instr) : Prop :=
  ∀ u, Core b N u → Inv b N j u →
    (∀ a, writeTarget u i = some a → Allowed b N a) ∧
    Inv b N ((i.exec (e+j) u).1 - e) (i.exec (e+j) u).2

/-- Consecutive verification conditions in program order. -/
def Segment (e b N : ℕ) : ℕ → Program → Prop
  | _, [] => True
  | j, i::q => Valid e b N j i ∧ Segment e b N (j+1) q

theorem Segment.append (a : Segment e b N j q) (h : Segment e b N (j+q.length) r) :
    Segment e b N j (q ++ r) := by
  induction q generalizing j with
  | nil => exact h
  | cons i q ih =>
    rw [Segment] at a
    rw [List.cons_append, Segment]
    exact ⟨a.1, ih a.2 (by rw [Nat.add_right_comm j 1]; exact h)⟩

theorem Segment.get (a : Segment e b N j q) (get : q[k]? = some i) :
    Valid e b N (j+k) i := by
  induction q generalizing j k with
  | nil => simp at get
  | cons op q ih =>
    rw [Segment] at a
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at get
      exact get ▸ a.1
    | succ k =>
      rw [List.getElem?_cons_succ] at get
      rw [show j+k.succ = j+1+k by omega]
      exact ih a.2 get

end Frame

#print axioms Frame.Core.next
#print axioms Frame.Segment.get

end CVPRelease.CorrInit
