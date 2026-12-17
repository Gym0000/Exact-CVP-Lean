import ExactCVP.ReleaseWeightsRejection

/-!
# Axiom-free executable presentation

The supplied programs are left intact. Explicit finite zero and natural
power avoid the instance dependencies of the corresponding overloaded
notation. The comparison theorems below relate both presentations on
every input, including the transports across the two definitions of total.
-/

namespace CVPRelease.Weights.Pure

/-- Zero in a nonempty finite interval. -/
def first {n : ℕ} : Fin (n + 1) := ⟨0, Nat.succ_pos _⟩

/-- Integer total. -/
def total : {N : ℕ} → (Fin N → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, A => A first + total (fun i => A i.succ)

/-- Cumulative scan from a given offset. -/
def scan : {N : ℕ} → (A : Fin N → ℕ) → (base t : ℕ) →
    base ≤ t → t < base + total A → Fin N
  | 0, _, _, _, lo, hi => (Nat.not_lt_of_ge lo hi).elim
  | _ + 1, A, base, t, _, hi =>
    if h : t < base + A first then first
    else (scan (fun i => A i.succ) (base + A first) t (Nat.le_of_not_lt h)
      (Nat.lt_of_lt_of_eq hi (Nat.add_assoc base (A first) _).symm)).succ

/-- Index corresponding to a uniform ticket. -/
def ticket {N : ℕ} (A : Fin N → ℕ) (t : Fin (total A)) : Fin N :=
  scan A 0 t.val (Nat.zero_le _) (Nat.lt_of_lt_of_eq t.isLt (Nat.zero_add _).symm)

/-- Interpret bits with the most significant bit first. -/
def word : {k : ℕ} → (Fin k → Bool) → ℕ
  | 0, _ => 0
  | k + 1, x =>
    let tail := word (fun i => x i.succ)
    if x first then Nat.pow 2 k + tail else tail

/-- Use the first block in range. -/
def firstAccepted (m : ℕ) : {r : ℕ} → Tape m r → Option (Fin m)
  | 0, _ => none
  | _ + 1, bits =>
    if h : word (bits first) < m then some ⟨word (bits first), h⟩
    else firstAccepted m (fun i => bits i.succ)

/-- Full bounded draw with an arbitrary fixed fallback. -/
def draw {N r : ℕ} (A : Fin N → ℕ) (fallback : Fin N) (bits : Tape (total A) r) : Fin N :=
  match firstAccepted (total A) bits with
  | some t => ticket A t
  | none => fallback

variable {N k r m : ℕ}

theorem first_eq : @first N = 0 := rfl

theorem total_eq (A : Fin N → ℕ) : total A = Weights.total A := by
  induction N with
  | zero => rfl
  | succ n ih => rw [total, Weights.total, first_eq, ih]

theorem scan_eq (A : Fin N → ℕ) (base t : ℕ) (lo : base ≤ t)
    (hi : t < base + total A) (hi' : t < base + Weights.total A) :
    scan A base t lo hi = Weights.scan A base t lo hi' := by
  induction N generalizing base with
  | zero => exact (Nat.not_lt_of_ge lo hi).elim
  | succ n ih =>
    rw [scan, Weights.scan]
    split
    · rw [dite_eq_left (by assumption)]
      rfl
    · rw [dite_eq_right (by assumption)]
      exact congrArg Fin.succ (ih _ _ _ _ _)

theorem ticket_eq (A : Fin N → ℕ) (t : Fin (total A)) :
    ticket A t = Weights.ticket A (Fin.cast (total_eq A) t) :=
  scan_eq A _ _ _ _ _

theorem word_eq (x : Fin k → Bool) : word x = Weights.word x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [word, Weights.word, ih, first_eq]
    rfl

theorem firstAccepted_eq (x : Tape m r) :
    firstAccepted m x = Weights.firstAccepted m x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [firstAccepted, Weights.firstAccepted]
    simp only [first_eq, word_eq, ih]

/-- Change only the type of the tape, retaining every bit. -/
theorem draw_eq (A : Fin N → ℕ) (fallback : Fin N) (x : Tape (total A) r) :
    draw A fallback x = Weights.draw A fallback
      (cast (congrArg (fun m => Tape m r) (total_eq A)) x) := by
  have transport (a b : ℕ) (h : a = b) (y : Tape a r) :
      Weights.firstAccepted b (cast (congrArg (fun m => Tape m r) h) y) =
      (Weights.firstAccepted a y).map (Fin.cast h) := by
    subst b
    simp
  unfold draw Weights.draw
  rw [firstAccepted_eq, transport]
  cases Weights.firstAccepted (total A) x with
  | none => rfl
  | some t => exact ticket_eq A t

end CVPRelease.Weights.Pure

