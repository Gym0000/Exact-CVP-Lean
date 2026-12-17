module

public import CVP.FixedMoves
public import Mathlib.Logic.Function.Iterate

/-!
# Capped deterministic correction

Use the *same* ordered table at every step, with a fresh objective for the
current coefficient vector. A pass which confirms a local minimum counts
against the cap. Exhaustion discards the record, even when its last update
would be stationary on the next pass. This is the finite algorithm layer.
The RAM scan lemma below starts from placed keys for a single pass.
-/

@[expose] public section
namespace CVP.FixedMoves

open CVPBase.Distance CVPBase.Selection LinftySVP.Algorithm

variable {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
  (us : List (Fin n → ℤ)) (c : Fin n → ℤ)

/-- Position in the actual move table, including the leading zero. -/
def index : ℕ :=
  (firstMin (key B t (move c 0)) (us.map fun u => key B t (move c u))).1

def chosen : Fin n → ℤ := (0 :: us)[index B t us c]?.getD 0

def advance : Fin n → ℤ := move c (chosen B t us c)

theorem chosen_spec : Choice B t c us (index B t us c) (chosen B t us c) := by
  have hf := firstAt_by_key (fun u => key B t (move c u))
    (fun u => squared B t (move c u)) (fun u v => key_le_iff B t _ _) 0 us
  obtain ⟨u, h⟩ := choice_of_first B t c us hf
  have found : (0 :: us)[index B t us c]? = some u := h.found
  rw [chosen, found]
  exact h

theorem advance_le (u : Fin n → ℤ) (hu : u ∈ 0 :: us) :
    squared B t (advance B t us c) ≤ squared B t (move c u) := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hu
  exact ((chosen_spec B t us c).best j _ hj).1

theorem stationary_iff :
    advance B t us c = c ↔ index B t us c = 0 :=
  (chosen_spec B t us c).unchanged

theorem stationary_iff_min :
    advance B t us c = c ↔ ∀ u ∈ 0 :: us, squared B t c ≤ squared B t (move c u) :=
  (stationary_iff B t us c).trans (chosen_spec B t us c).stop

theorem advance_strict (h : advance B t us c ≠ c) :
    squared B t (advance B t us c) < squared B t c :=
  (chosen_spec B t us c).descent (mt (stationary_iff B t us c).mpr h)

/-- The index computed by the finite routine agrees with any certified
first-minimum choice, even when several occurrences have the same key. -/
theorem agree {i : ℕ} {u : Fin n → ℤ} (p : Choice B t c us i u) :
    i = index B t us c ∧ u = chosen B t us c := by
  have q := chosen_spec B t us c
  have a := p.best _ _ q.found
  have b := q.best _ _ p.found
  have eq := le_antisymm a.1 b.1
  have hi := Nat.le_antisymm (a.2 eq) (b.2 eq.symm)
  subst i
  exact ⟨rfl, Option.some.inj (p.found.symm.trans q.found)⟩

/-- Identify the physical registers in the existing charged scan with
the index and score used at the next transition of the bounded algorithm. -/
theorem scan_advance (base : ℕ) (hb : 12 ≤ base) :
    let ks := keys B t c us
    let mem := Program.pack base ks
    ∃ s, run Program.host (Program.fuel us.length) (init mem) = PMF.pure s ∧
      s.halted = true ∧ s.mem 11 = ↑(index B t us c) ∧
      s.mem 10 = key B t (advance B t us c) ∧
      (rows c us)[(s.mem 11).toNat]? = some (advance B t us c) ∧
      (∀ a, 12 ≤ a → s.mem a = mem a) ∧
      s.time ≤ Program.costBound base us.length (maxBits ks) ∧
      s.peak ≤ (us.length + 3) * (2 * Program.widthBound 3 base us.length (maxBits ks) + 1) +
        2 * s.time := by
  obtain ⟨s, i, u, law, halt, idx, val, h, frame, time, peak⟩ := run_step B t c us base hb
  obtain ⟨rfl, rfl⟩ := agree B t us c h
  refine ⟨s, law, halt, idx, val, ?_, frame, time, peak⟩
  rw [idx, Int.toNat_natCast, rows, List.getElem?_map, h.found]
  rfl

/-- Result and number of scans, including the final test. -/
def correct : ℕ → (Fin n → ℤ) → Option (Fin n → ℤ) × ℕ
  | 0, _ => (none, 0)
  | k + 1, a =>
    if index B t us a = 0 then (some a, 1)
    else
      let out := correct k (advance B t us a)
      (out.1, out.2 + 1)

/-- Continue a stationary trajectory by stuttering, for analysis only. -/
abbrev walk (k : ℕ) := (advance B t us)^[k] c

theorem walk_succ (k : ℕ) :
    walk B t us c (k+1) = advance B t us (walk B t us c k) :=
  Function.iterate_succ_apply' _ _ _

/-- Exact accounting of the first stationary pass or of exhaustion. -/
theorem correct_spec (cap : ℕ) :
    ∃ j ≤ cap,
      (∀ i < j, squared B t (walk B t us c (i+1)) < squared B t (walk B t us c i)) ∧
      ((j = cap ∧ correct B t us cap c = (none, cap)) ∨
       (j < cap ∧ advance B t us (walk B t us c j) = walk B t us c j ∧
          correct B t us cap c = (some (walk B t us c j), j + 1))) := by
  induction cap generalizing c with
  | zero => exact ⟨0, le_rfl, by simp, .inl ⟨rfl, rfl⟩⟩
  | succ cap ih =>
    rw [correct]
    split
    · next h => exact ⟨0, Nat.zero_le _, by simp,
        .inr ⟨by omega, (stationary_iff B t us c).mpr h, rfl⟩⟩
    · next h =>
      obtain ⟨j, hj, desc, status⟩ := ih (advance B t us c)
      refine ⟨j+1, by omega, ?_, ?_⟩
      · rintro (_ | i) hi
        · exact (chosen_spec B t us c).descent h
        · exact desc i (by omega)
      · rcases status with ⟨rfl, endEq⟩ | ⟨lt, fixed, endEq⟩
        · exact .inl ⟨rfl, by rw [endEq]⟩
        · exact .inr ⟨by omega, fixed, by rw [endEq]; rfl⟩

/-- In particular a final improvement consumes the last pass without
producing an accepted result. One more pass tests the new state. -/
theorem correct_last (k : ℕ) :
    (correct B t us (k+1) c).1 =
      if index B t us (walk B t us c k) = 0 then some (walk B t us c k) else none := by
  induction k generalizing c with
  | zero => by_cases h : index B t us c = 0 <;> simp [correct, walk, h]
  | succ k ih =>
    rw [correct]
    split
    · next h =>
      have he := Function.iterate_fixed ((stationary_iff B t us c).mpr h) (k+1)
      simp only [walk, he, h, ↓reduceIte]
    · exact ih (advance B t us c)

/-- Every iterated residual stays in the original parity class, in
coefficient coordinates, independently of the quality of the table. -/
theorem walk_parity (k : ℕ) : ∃ u, walk B t us c k = move c u := by
  induction k with
  | zero => exact ⟨0, (move_zero c).symm⟩
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih
    rw [walk_succ, advance]
    refine ⟨v + chosen B t us (walk B t us c k), ?_⟩
    funext a
    simp only [move, Pi.add_apply]
    rw [hv]
    simp only [move]
    omega

end CVP.FixedMoves
