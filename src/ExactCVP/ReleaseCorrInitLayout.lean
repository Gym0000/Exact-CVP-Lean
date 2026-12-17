import ExactCVP.ReleaseCorrInitRow

/-! # Physical entry conditions and the resident correction interface -/

namespace CVPRelease.CorrInit

open LinftySVP.Algorithm (Program State Memory run bits space WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun RowAt Observed Log)
open Correction (count)

open Config (desc coeff cp up layout)
open CVPBase.Distance (clear denominator)

variable {m n N K : ℕ} {p : Config} {u v : Memory}
  {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c : Fin n → ℤ} {us : List (Fin n → ℤ)}

structure Ports (p : Config) (m n K : ℕ) (u : Memory) : Prop where
  rows : u 100 = ↑m
  cols : u 101 = ↑n
  base : u 102 = ↑p.base
  matrix : u 103 = ↑p.matrixBase
  target : u 104 = ↑p.targetBase
  moves : u 105 = ↑p.moveBase
  number : u 106 = ↑K
  budget : u 107 = ↑p.cap

/-- No order between the three read-only inputs is required. Only
occupied matrix and target addresses need to avoid the prepended row. -/
structure Space (p : Config) (m n N : ℕ) : Prop where
  high : 258 ≤ p.base
  matrix : p.cp N n + n ≤ p.matrixBase
  target : p.cp N n + n ≤ p.targetBase
  before : p.cp N n + n ≤ p.up n
  matrixFree : ∀ (i : Fin m) (j : Fin n), p.matrixBase + i.val*n + j.val ∉ rg (p.up n) n
  targetFree : ∀ i : Fin m, p.targetBase + i.val ∉ rg (p.up n) n

/-- The move list starts exactly at moveBase, with no assumed leading zero. -/
structure Data (p : Config) (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (c : Fin n → ℤ) (us : List (Fin n → ℤ)) (u : Memory) : Prop where
  matrix : ∀ i j, u (p.matrixBase+i.val*n+j.val) = clear (denominator B t) (B i j)
  target : ∀ i, u (p.targetBase+i.val) = clear (denominator B t) (t i)
  current : RowAt u (p.cp (count us) n) c
  moves : ∀ i x, us[i]? = some x → RowAt u (p.moveBase+i*n) x

structure Entry (p : Config) (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (c : Fin n → ℤ) (us : List (Fin n → ℤ)) (u : Memory) : Prop where
  ports : Ports p m n us.length u
  space : Space p m n (count us)
  data : Data p B t c us u

/-- A genuine call site, with the strict extra inequality for the spill. -/
structure Installed (p : Config) (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (c : Fin n → ℤ) (us : List (Fin n → ℤ)) (u : Memory) : Prop where
  space : Space p m n (count us)
  ready : Correction.Ready B t c us (p.layout (count us) n) p.base (p.cp (count us) n) (p.up n) u
  cap : u 28 = ↑p.cap
  room : p.base + count us + 9 < (p.layout (count us) n).coeff

namespace Space

theorem bounds (h : Space p m n N) :
    258 ≤ p.desc N ∧ p.desc N + 10 ≤ p.cp N n ∧ p.cp N n + n ≤ p.up n ∧
    p.up n + n = p.moveBase := by
  have := h.high
  have := h.before
  unfold cp coeff desc up at *
  omega

theorem limit (h : Space p m n N) :
    256 < (p.window m).hi ∧ p.moveBase ≤ (p.window m).hi ∧
    p.matrixBase ≤ (p.window m).hi ∧ p.targetBase ≤ (p.window m).hi ∧
    m ≤ (p.window m).hi ∧ p.cap ≤ (p.window m).hi := by
  obtain ⟨_, _, _, _⟩ := h.bounds
  simp only [Config.window]
  omega

theorem keep (h : Space p m n N) {a : ℕ} (ha : p.cp N n ≤ a)
    (free : a ∉ rg (p.up n) n) : a ∉ initWrites p N n := by
  have := h.bounds
  rw [mem_initWrites]
  rw [mem_rg] at free
  omega

theorem prior (h : Space p m n N) {a : ℕ} (lo : 29 ≤ a) (ctrl : a ≠ 256)
    (lt : a < p.desc N) : a ∉ initWrites p N n := by
  have := h.bounds
  rw [mem_initWrites]
  omega

theorem reserve (h : Space p m n N) {a : ℕ} (lo : p.desc N + 8 ≤ a) (hi : a < p.up n) :
    a ∉ initWrites p N n := by
  have := h.bounds
  rw [mem_initWrites]
  omega

theorem keepData (h : Space p m n (count us)) (d : Data p B t c us u)
    (fr : SameOutside (initWrites p (count us) n) u v) : Data p B t c us v := by
  have := h.bounds
  refine ⟨fun i j => (fr _ (h.keep (by have := h.matrix; omega) (h.matrixFree i j))).trans
    (d.matrix i j), fun i => (fr _ (h.keep (by have := h.target; omega) (h.targetFree i))).trans
    (d.target i), ?_, ?_⟩
  · exact fun i => (fr _ (h.reserve (by omega) (by omega))).trans (d.current i)
  · exact fun i x get j => (fr _ (h.keep (by omega) (by rw [mem_rg]; omega))).trans
      (d.moves i x get j)

end Space

structure Registers (p : Config) (m n N : ℕ) (u : Memory) : Prop where
  header : CVPBase.Selection.Batch.Header u (p.layout N n) m n p.base N
  current : u 24 = ↑(p.cp N n)
  moves : u 25 = ↑(p.up n)
  budget : u 28 = ↑p.cap

theorem Registers.keep (h : Registers p m n N u)
    (fr : ∀ a, 18 ≤ a → a < 29 → v a = u a) : Registers p m n N v := by
  refine ⟨⟨h.header.low, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals rw [fr _ (by decide) (by decide)]
  all_goals first | exact h.header.rows | exact h.header.cols | exact h.header.matrix
                  | exact h.header.target | exact h.header.coeff | exact h.header.stride
                  | exact h.header.table | exact h.header.length | exact h.current
                  | exact h.moves | exact h.budget

/-- The exact descriptor image in register order. -/
def values (p : Config) (m n N : ℕ) : Fin 8 → ℤ :=
  ![↑m, ↑n, ↑p.matrixBase, ↑p.targetBase, ↑(p.coeff N), ↑n, ↑(p.cp N n), ↑(p.up n)]

theorem Registers.row (h : Registers p m n N u) : RowAt u 18 (values p m n N) := by
  intro i
  fin_cases i
  · exact h.header.rows
  · exact h.header.cols
  · exact h.header.matrix
  · exact h.header.target
  · exact h.header.coeff
  · exact h.header.stride
  · exact h.current
  · exact h.moves

theorem Space.fits (h : Space p m n N) (i : Fin 8) :
    bits (values p m n N i) ≤ ((p.window m).env 0).width := by
  have := h.limit
  have := h.bounds
  have : p.coeff N ≤ p.cp N n := Nat.le_add_right ..
  fin_cases i <;> simp only [values, Matrix.cons_val_zero,
    Fin.zero_eta, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val] <;> apply address_word <;> omega

theorem installed (s : Space p m n (count us)) (d : Data p B t c us u)
    (h : Registers p m n (count us) u)
    (saved : RowAt u (p.desc (count us)) (values p m n (count us)))
    (zero : RowAt u (p.up n) (0 : Fin n → ℤ)) : Installed p B t c us u := by
  have mat := s.matrix
  have tar := s.target
  have sep := s.before
  have endRow := s.bounds.2.2.2
  have room : p.base + count us + 9 < (p.layout (count us) n).coeff := Nat.lt_succ_self _
  have hi : (p.layout (count us) n).coeff + (0::us).length*n = p.cp (count us) n := rfl
  refine ⟨s, ⟨⟨⟨h.header, h.current, h.moves, ?_, ?_, ?_, hi.le, ?_, d.matrix,
    d.target, d.current, ?_⟩, ?_, ?_, CVP.ResidentRound.Separated.of_high mat tar sep⟩,
    room.le⟩, h.budget, room⟩
  · exact Nat.le_add_right _ 10
  · exact hi.le.trans ((Nat.le_add_right ..).trans mat)
  · exact hi.le.trans ((Nat.le_add_right ..).trans tar)
  · exact hi.le.trans ((Nat.le_add_right ..).trans sep)
  · intro i x get j
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at get
      subst x
      simpa only [Nat.zero_mul, Nat.add_zero] using zero j
    | succ i =>
      rw [List.getElem?_cons_succ] at get
      rw [Nat.succ_mul, Nat.add_comm (i*n), ← Nat.add_assoc, endRow]
      exact d.moves i x get j
  · exact Nat.add_le_add_left (by decide : 8 ≤ 10) _
  · intro j hj
    exact (saved ⟨j, Nat.lt_succ_of_le hj⟩).trans (h.row ⟨j, Nat.lt_succ_of_le hj⟩).symm

#print axioms installed
#print axioms Space.keepData

end CVPRelease.CorrInit
