import ExactCVP.ReleaseCorrFrameArena

/-!
# Assertions at instruction offsets in the resident loop

Offsets refer to `Correction.code 0`. Only the PC and branch targets need
translation at a different entry. The assertions concern the words used
to form destinations. Arithmetic data, scores and fuel are unrestricted.
-/

namespace CVPRelease.CorrFrame.Arena

open LinftySVP.Algorithm (Memory Instr Program)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)

variable (a : Arena)

/-- The gate computes the counter address in register 4. -/
def gate (p : ℕ) (u : Memory) : Prop :=
  u 19 = ↑a.n ∧ u 22 = ↑a.dst ∧
    if p = 0 ∨ p = 10 then True
    else if p = 1 then u 4 = ↑(a.base+a.N)
    else if p = 2 then u 4 = ↑(a.base+a.N) ∧ u 5 = 8
    else u 4 = ↑(a.base+a.N+8)

/-- In the descending generator the strict bound starts after the subtraction. -/
def generate (p : ℕ) (u : Memory) : Prop :=
  u 22 = ↑a.dst ∧ (if p = 11 then True else u 1 = 1) ∧
    0 ≤ u 0 ∧ u 0 ≤ ↑(a.N*a.n) ∧
    (if p = 14 then 0 < u 0 else if 15 ≤ p ∧ p ≤ 23 then u 0 < ↑(a.N*a.n) else True) ∧
    (if p = 23 then u 7 = ↑a.dst + u 0 else True)

/-- During a dot product, cursor plus remaining length is constant.
The cursor is incremented two instructions before the length is decremented. -/
def produce (p : ℕ) (u : Memory) : Prop :=
  if p = 25 then True else
  u 28 = 1 ∧
    if p = 26 then True
    else if p = 27 then u 29 = 0
    else if p = 28 then u 29 = 0 ∧ u 17 = ↑a.base
    else if p = 30 then True
    else ↑a.base ≤ u 17 ∧
      (if p = 67 ∨ p = 68 then u 17 + u 24 = ↑(a.base+a.N) + 1
       else u 17 + u 24 = ↑(a.base+a.N)) ∧
      (if p = 29 ∨ p = 69 then True else 0 < u 24)

/-- Offset 89 begins the reload of the eight descriptor words. -/
def reload (p : ℕ) (u : Memory) : Prop :=
  (if p = 89 then True else u 4 = ↑(a.base+a.N+(p-91)/2)) ∧
    (if p ≤ 90 then True else u 5 = 1) ∧
    (if p ≤ 93 then True else u 19 = ↑a.n) ∧
    (if p ≤ 99 then True else u 22 = ↑a.dst) ∧
    (if p ≤ 103 then True else u 24 = ↑a.cp)

/-- The point copy uses the reloaded column count and point pointer.
The next pass needs the candidate pointer again at its original base. -/
def commit (p : ℕ) (u : Memory) : Prop :=
  u 19 = ↑a.n ∧ u 22 = ↑a.dst ∧ u 24 = ↑a.cp ∧
    (if p = 106 then True else u 1 = 1) ∧
    (if p = 108 then u 7 = 0 else True) ∧
    (if p < 109 then True else 0 ≤ u 0 ∧ u 0 ≤ ↑a.n) ∧
    (if p = 113 then 0 < u 0 else if 114 ≤ p ∧ p ≤ 117 then u 0 < ↑a.n else True) ∧
    (if p = 117 then u 6 = ↑a.cp + u 0 else True)

/-- The first-minimum scan (70 through 88) writes only low scratch. -/
def need (p : ℕ) (u : Memory) : Prop :=
  if p ≤ 10 then a.gate p u else
  if p ≤ 24 then a.generate p u else
  if p ≤ 69 then a.produce p u else
  if p ≤ 88 then True else
  if p ≤ 105 then a.reload p u else
  if p ≤ 119 then a.commit p u else True

/-- One real instruction must write inside the set and establish the
assertion at its actual successor, including a taken back edge. -/
def Rule (p : ℕ) (i : Instr) : Prop :=
  ∀ u : Memory, a.Fixed u → a.need p u →
    (∀ d, writeTarget u i = some d → d ∈ a.core) ∧
      a.need (i.exec p u).1 (i.exec p u).2

/-- A finite series of proof obligations, indexed by the offset of the first instruction. -/
def Checks (p : ℕ) (q : Program) : Prop :=
  ∀ j i, q[j]? = some i → a.Rule (p+j) i

variable {a} {p : ℕ} {q r : Program} {i : Instr}

theorem checks_nil : a.Checks p [] := by simp [Checks]

theorem checks_cons : a.Checks p (i::q) ↔ a.Rule p i ∧ a.Checks (p+1) q := by
  constructor
  · intro h
    exact ⟨h 0 _ rfl, fun j op get => by
      rw [show p+1+j = p+(j+1) by omega]
      exact h (j+1) op get⟩
  · rintro ⟨h, rest⟩ (_ | j) op get
    · obtain rfl := Option.some.inj get
      exact h
    · rw [show p+j.succ = p+1+j by omega]
      exact rest j op get

theorem Checks.append (left : a.Checks p q) (right : a.Checks (p+q.length) r) :
    a.Checks p (q ++ r) := by
  intro j op get
  by_cases lt : j < q.length
  · rw [List.getElem?_append_left lt] at get
    exact left _ _ get
  · rw [List.getElem?_append_right (by omega)] at get
    rw [show p+j = p+q.length+(j-q.length) by omega]
    exact right _ _ get

/-- Test the direct destination of a non-store. -/
def direct (op : Instr) : Bool :=
  match op with
  | .store .. => false
  | _ => (writeTarget 0 op).all fun d => decide (d < 30 ∧ d ≠ 26 ∧ d ≠ 27)

theorem Rule.direct (ok : direct i = true)
    (step : ∀ u : Memory, a.Fixed u → a.need p u → a.need (i.exec p u).1 (i.exec p u).2) :
    a.Rule p i := by
  intro u fixed pre
  refine ⟨?_, step u fixed pre⟩
  intro d hit
  apply mem_body.mpr
  left
  cases i <;> simp [direct, writeTarget] at ok hit <;> subst d <;> exact ok

end CVPRelease.CorrFrame.Arena

#print axioms CVPRelease.CorrFrame.Arena.Rule.direct
#print axioms CVPRelease.CorrFrame.Arena.Checks.append
