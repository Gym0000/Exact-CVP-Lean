import ExactCVP.ReleaseRectSetupHalt

/-! # Placed tests with dirty caller memory and a destructive continuation -/
namespace CVPRelease.RectSetup
namespace Boundary

open LinftySVP.Algorithm (Program State Memory init_wellFormed run)
open RecoverRows.Boundary (caller)
open Spec (Coeff)
open RSA.RAM.Lib.Compose (apart_disjoint)

/-- The instruction at return would overwrite the new padding frontier. -/
def host : Program := [.halt, .halt] ++ code 2 ++ [.const 111 (-1), .halt]

theorem here : Guest.Placed host 2 (code 2) := by
  intro i hi
  rw [host, List.getElem?_append_left (by simp; omega),
    List.getElem?_append_right (by simp)]
  simp

theorem next : host[40]? = some (.const 111 (-1)) := by
  rw [host, List.getElem?_append_right (by simp [length])]
  simp [length]

def bases : Bank := ⟨265,267,271,277,278,279,281,284,285⟩
def matrix : Spec.Basis 1 1 := !![Rat.ofInt 1]
def target : Fin 1 → ℚ := ![Rat.ofInt 1]
def cleared := Twice.prepare matrix target target ![Rat.ofInt 0]
def shift : Coeff 1 := ![-2]

/-- The first two pairs yield the same midpoint. Their differences
are opposite, so the first difference retains the earlier pair. -/
def pairs : List (Twice.Pair 1) := [(![-3],![1]), (![1],![-3]), (![1],![1])]
def ys : List (Coeff 1) := [![5]]

def rows : Twice.Tables 1 2 3 1 :=
  rectangle cleared shift pairs ys (by decide) (by decide)

def data : RecoverRows.Arrays 1 2 3 2 where
  X := ![![-3],![1]]
  mid := ![(1,0),(1,1)]
  diff := ![(0,1),(1,0),(1,1)]

def words (old : ℕ → ℤ) : ℕ → ℤ
  | 120 => 1
  | 121 => 265
  | 122 => 267
  | 123 => 271
  | 124 => 277
  | 125 => 278
  | 126 => 285
  | 127 => 2
  | 128 => 3
  | 129 | 130 => 1
  | 131 => 279
  | 132 => 281
  | 133 => 284
  | 265 => -3
  | 266 | 267 => 1
  | 268 => 0
  | 269 | 270 => 1
  | 271 => 0
  | 272 | 273 => 1
  | 274 => 0
  | 275 | 276 => 1
  | 277 => 5
  | 278 => -2
  | 279 => -6
  | 280 => -2
  | 281 => -4
  | 282 => 4
  | 283 => 0
  | 284 => 8
  | i => old i

theorem space : Space bases 1 2 3 1 1 2 := by
  constructor
  all_goals first | exact apart_disjoint (.inl (by decide)) | constructor <;> decide

theorem signed (old : ℕ → ℤ) : Raw bases cleared data rows shift (caller 285 (words old)).mem := by
  refine ⟨space, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, RecoverRows.Boundary.clean 285 (words old)⟩
  · constructor <;> rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i; fin_cases i <;> exact ⟨rfl, rfl⟩
  · intro i; fin_cases i <;> exact ⟨rfl, rfl⟩
  · intro i j; fin_cases i; fin_cases j; rfl
  · intro i; fin_cases i; rfl
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j; fin_cases i; fin_cases j; rfl

theorem signed_placed (old : ℕ → ℤ) :
    let s := caller 285 (words old)
    ∃ t, run host 33 s = PMF.pure t ∧ t.pc = 40 ∧ host[t.pc]? = some (.const 111 (-1)) ∧
      t.halted = false ∧ Start bases cleared data rows shift t ∧
      t.mem 104 = 1 ∧ t.mem 111 = 286 ∧ t.mem 264 = 285 ∧
      t.mem 260 = 267 ∧ t.mem 261 = 271 ∧ t.mem 285 = 0 ∧
      ∀ j ≤ 33, ∀ u ∈ (run host j s).support, u.mem 257 = old 257 ∧
        u.mem 120 = 1 ∧ u.mem 279 = -6 ∧ u.mem 284 = 8 := by
  intro s
  obtain ⟨t, ret⟩ := placed (s := s) (signed old) rfl (init_wellFormed s.mem) here
  have pc : t.pc = 40 := ret.physical.pc
  have pub := ret.published
  refine ⟨_, ret.run_eq, pc, pc.symm ▸ next, ret.physical.live, ret.ready, pub.inputs.side,
    pub.inputs.pad, pub.header.dst, pub.header.mid, pub.header.diff,
    (ret.input.keep ret.path.frame).clean 285 le_rfl, ?_⟩
  intro j hj u hu
  have fr := ret.physical.frame j hj u hu
  exact ⟨fr 257 (by decide), fr 120 (by decide), fr 279 (by decide), fr 284 (by decide)⟩

#print axioms signed
#print axioms signed_placed

end Boundary

end CVPRelease.RectSetup
