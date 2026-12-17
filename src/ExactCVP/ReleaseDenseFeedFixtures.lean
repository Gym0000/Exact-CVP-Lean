import ExactCVP.ReleaseDenseFeedCalls

/-! # Relocated callers with old scratch, stale peak and aliased signed arrays -/

namespace CVPRelease.DenseFeed.Test
open LinftySVP.Algorithm (State Memory Program init)
open CVP.Parameters (paper)

variable {m n : ℕ}

def host (o : Side) (pc : ℕ) : Program :=
  List.replicate pc .halt ++ program o 1 pc ++ [.const 190 0, .halt]

theorem embedded (o : Side) (pc : ℕ) : Guest.Placed (host o pc) pc (program o 1 pc) := by
  intro i hi
  have bound : pc+i < (List.replicate pc .halt ++ program o 1 pc : Program).length := by
    rw [List.length_append, List.length_replicate]
    omega
  rw [host, List.getElem?_append_left bound, List.getElem?_append_right (by simp)]
  simp

theorem after (o : Side) (pc : ℕ) : (host o pc)[pc+872]? = some (.const 190 0) := by
  have len : (List.replicate pc .halt ++ program o 1 pc : Program).length = pc+872 := by
    rw [List.length_append, List.length_replicate, length]
  rw [host, List.getElem?_append_right len.le, len, Nat.sub_self]
  rfl

def word (d : Source m n) (old : ℕ → ℤ) : ℕ → ℤ
  | 120 => m
  | 121 => n
  | 122 => d.c.q
  | 123 => d.c.h
  | 124 => d.xs.length
  | 125 => d.ys.length
  | 126 => d.X
  | 127 => d.Y
  | 128 => d.shift
  | 129 => d.F
  | 130 => d.matrix
  | 131 => d.target
  | 212 => Meter.limit d.c n
  | i => old i

noncomputable def start (d : Source m n) (pc : ℕ) (old : ℕ → ℤ) : State :=
  let mem : Memory := Finsupp.onFinset (Finset.range d.F)
    (fun i => if i < d.F then word d old i else 0)
    (by intro i hi; rw [Finset.mem_range]; by_contra h; simp [h] at hi)
  { init mem with pc := pc, time := 37, peak := 0 }

theorem words (d : Source m n) (pc : ℕ) (old : ℕ → ℤ) (h : 265 ≤ d.F) :
    Words d (start d pc old).mem := by
  have get (i : ℕ) (hi : i ≤ 212) : (start d pc old).mem i = word d old i :=
    ite_eq_left (by omega)
  constructor <;> rw [get _ (by decide)] <;> rfl

theorem fresh (d : Source m n) (pc : ℕ) (old : ℕ → ℤ) :
    Guest.Clean d.F (start d pc old).mem := fun _ hi => ite_eq_right (Nat.not_lt.mpr hi)

/-- The matrix is -1 and the original target is -3/2. Clearing at the
common denominator 2 gives the first two words of X. The second word of
X is also the first word of Y, whose second word is the shift. -/
def signed : Source 1 1 :=
  ⟨paper, Matrix.of (fun _ _ => Tiny.integerQ (-1)), fun _ => Tiny.fraction (-3) 2,
    fun _ => true, [![-2], ![-3]], [![-3], ![1], ![-2], ![7]],
    265, 266, 267, 270, 265, 266⟩

def data (old : ℕ → ℤ) : ℕ → ℤ
  | 265 => -2
  | 266 => -3
  | 267 => 1
  | 268 => -2
  | 269 => 7
  | i => old i

theorem signed_input (pc : ℕ) (old : ℕ → ℤ) :
    Input signed (start signed pc (data old)).mem := by
  refine ⟨?_, ?_, ?_, words _ _ _ (by decide), fresh _ _ _⟩
  · unfold Source.Dense
    decide
  · constructor <;> constructor <;> decide
  · constructor
    · intro i j
      change Fin 2 at i
      fin_cases i <;> fin_cases j <;> rfl
    · intro i j
      change Fin 4 at i
      fin_cases i <;> fin_cases j <;> rfl
    · intro i
      fin_cases i
      rfl
    · intro i j
      fin_cases i
      fin_cases j
      rw [ScoreRAM.clearedX, ← Twice.inputDen_eq]
      rfl
    · intro i
      fin_cases i
      rw [ScoreRAM.clearedV, ← Twice.inputDen_eq]
      rfl

/-- Empty physical intervals may all start at F. The first list still
has one occurrence, so the draw in the forward order has zero bits. -/
def empty (v : ℕ) : Source 0 0 :=
  ⟨paper, Matrix.of (fun _ _ => Tiny.zeroQ), fun _ => Tiny.zeroQ, fun _ => false,
    List.replicate 1 0, List.replicate v 0, 265, 265, 265, 265, 265, 265⟩

theorem strict (v : ℕ) : (empty v).Dense ↔ 1 < v := by
  simp [Source.Dense, empty, CVP.Parameters.hot]

theorem empty_input {v : ℕ} (hv : 1 < v) (pc : ℕ) (old : ℕ → ℤ) :
    Input (empty v) (start (empty v) pc old).mem := by
  refine ⟨(strict v).mpr hv, ?_, ?_, words _ _ _ le_rfl, fresh _ _ _⟩
  · constructor <;> constructor <;> simp [empty]
  · exact ⟨fun _ i => Fin.elim0 i, fun _ i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

#print axioms host
#print axioms embedded
#print axioms signed_input
#print axioms strict
#print axioms empty_input
end CVPRelease.DenseFeed.Test
