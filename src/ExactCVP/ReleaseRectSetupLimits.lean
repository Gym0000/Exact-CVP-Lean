import ExactCVP.ReleaseRectSetupBoundary

/-! # Real runs at the first doubling boundary and at zero stride -/
namespace CVPRelease.RectSetup
namespace Boundary

open LinftySVP.Algorithm (State init_wellFormed run)
open RecoverRows.Boundary (caller)
open RSA.RAM.Lib.Compose (apart_disjoint)

def flat (n c : ℕ) : Bank := ⟨269,265,267,269,269,269,269,269,269+c*n⟩

def emptyImages (n : ℕ) : Twice.Cleared 0 n := ⟨0,0,0⟩

def zeros (n : ℕ) : RecoverRows.Arrays n 1 1 1 :=
  ⟨0, fun _ => (0,0), fun _ => (0,0)⟩

def repeated (n c : ℕ) (pos : 0 < c) : Twice.Tables n 1 1 c :=
  ⟨fun _ => (0,0), fun _ => (0,0), 0, by decide, by decide, pos⟩

def rawWords (n c : ℕ) (old : ℕ → ℤ) : ℕ → ℤ
  | 120 => n
  | 121 | 124 | 125 | 131 | 132 | 133 => 269
  | 122 => 265
  | 123 => 267
  | 126 => ((269+c*n : ℕ) : ℤ)
  | 127 | 128 => 1
  | 129 => c
  | 130 => 0
  | i => old i

noncomputable def flatState (n c : ℕ) (old : ℕ → ℤ) :=
  caller (269+c*n) (fun i => if i < 265 then rawWords n c old i else 0)

theorem flatSpace (n c : ℕ) (pos : 0 < c) : Space (flat n c) n 1 1 c 0 1 := by
  have h := Nat.le_mul_of_pos_left n pos
  constructor
  all_goals first
    | exact apart_disjoint (.inl (by simp [flat]))
    | constructor <;> simp only [flat, one_mul, mul_zero] <;> omega

theorem flatRaw (n c : ℕ) (pos : 0 < c) (old : ℕ → ℤ) :
    Raw (flat n c) (emptyImages n) (zeros n) (repeated n c pos) 0 (flatState n c old).mem := by
  have high (i : ℕ) (hi : 265 ≤ i) : (flatState n c old).mem i = 0 := by
    change (if i < 269+c*n then (if i < 265 then rawWords n c old i else 0) else 0) = 0
    simp [not_lt_of_ge hi]
  refine ⟨flatSpace n c pos, ?_, ⟨fun _ => rfl, fun _ => rfl⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun i hi => high i (by simp only [flat] at hi; omega)⟩
  · have low (i : ℕ) (hi : i < 265) : (flatState n c old).mem i = rawWords n c old i := by
      change (if i < 269+c*n then (if i < 265 then rawWords n c old i else 0) else 0) = _
      rw [ite_eq_left (by omega), ite_eq_left hi]
    constructor <;> rw [low _ (by decide)] <;> rfl
  · exact fun _ _ => high _ (by simp only [flat]; omega)
  · exact fun _ => ⟨high _ (by simp only [flat]; omega), high _ (by simp only [flat]; omega)⟩
  · exact fun _ => ⟨high _ (by simp only [flat]; omega), high _ (by simp only [flat]; omega)⟩
  · exact fun _ _ => high _ (by simp only [flat]; omega)
  · exact fun _ => high _ (by simp only [flat]; omega)
  all_goals exact fun _ i => Fin.elim0 i

/-- The three coefficient inputs intentionally share the same base. -/
theorem flat_placed (n c : ℕ) (pos : 0 < c) (old : ℕ → ℤ) :
    ∃ t : State, run host (33+6*(n/10)) (flatState n c old) = PMF.pure t ∧
      t.pc = 40 ∧ t.mem 104 = ((2^(n/10) : ℕ) : ℤ) ∧ t.mem 102 = (c : ℤ) ∧
      t.mem 264 = ((269+c*n : ℕ) : ℤ) ∧ t.mem 111 = ((269+c*n+n : ℕ) : ℤ) ∧
      Start (flat n c) (emptyImages n) (zeros n) (repeated n c pos) 0 t := by
  obtain ⟨t, e⟩ := placed (flatRaw n c pos old) rfl (init_wellFormed (flatState n c old).mem) here
  rw [← tick_count]
  exact ⟨t, e.run_eq, e.physical.pc, e.published.inputs.side, e.published.inputs.lenZ,
    e.published.header.dst, e.published.inputs.pad, e.ready⟩

theorem edges (old : ℕ → ℤ) :
    (∃ t, run host 33 (flatState 9 1 old) = PMF.pure t ∧ t.mem 104 = 1 ∧ t.mem 111 = 287) ∧
    (∃ t, run host 39 (flatState 10 1 old) = PMF.pure t ∧ t.mem 104 = 2 ∧ t.mem 111 = 289) ∧
    (∃ t, run host 45 (flatState 29 1 old) = PMF.pure t ∧ t.mem 104 = 4 ∧ t.mem 111 = 327) := by
  obtain ⟨u, a, _, x, _, _, i, _⟩ := flat_placed 9 1 (by decide) old
  obtain ⟨v, b, _, y, _, _, j, _⟩ := flat_placed 10 1 (by decide) old
  obtain ⟨w, c, _, z, _, _, k, _⟩ := flat_placed 29 1 (by decide) old
  exact ⟨⟨u, a, x, i⟩, ⟨v, b, y, j⟩, ⟨w, c, z, k⟩⟩

/-- The count vastly exceeds the frontier. No loop runs over these rows. -/
theorem huge (old : ℕ → ℤ) :
    ∃ t, run host 33 (flatState 0 (2^200) old) = PMF.pure t ∧
      t.mem 102 = ((2^200 : ℕ) : ℤ) ∧ t.mem 104 = 1 ∧ t.mem 264 = 269 ∧ t.mem 111 = 269 := by
  obtain ⟨u, a, _, side, count, ans, pad, _⟩ := flat_placed 0 (2^200) (by positivity) old
  exact ⟨u, a, count, side, ans, pad⟩

/-- A side much larger than the entire setup address window is a data
word. It costs 200 doublings without allocating any side-length buffer. -/
theorem wide_side (old : ℕ → ℤ) :
    (window (flat 2000 1) 2000 1 1 1 0).hi = 4269 ∧
    4269 < (2^200 : ℕ) ∧
    ∃ t, run host 1233 (flatState 2000 1 old) = PMF.pure t ∧
      t.mem 104 = ((2^200 : ℕ) : ℤ) ∧ t.mem 264 = 2269 ∧ t.mem 111 = 4269 := by
  obtain ⟨u, a, _, side, _, ans, pad, _⟩ := flat_placed 2000 1 (by decide) old
  have bound : 4269 < (2^200 : ℕ) :=
    lt_of_lt_of_le (by decide : 4269 < (2^14 : ℕ)) (Nat.pow_le_pow_right (by decide) (by decide))
  exact ⟨by simp [window, ceiling, flat], bound, u, a, side, ans, pad⟩

#print axioms wide_side
#print axioms flat_placed
#print axioms edges
#print axioms huge

end Boundary

end CVPRelease.RectSetup
