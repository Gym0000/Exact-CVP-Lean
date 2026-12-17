import ExactCVP.ReleaseCorrInit
import ExactCVP.ReleaseCorrBatch
import ExactCVP.ReleaseScoreRAM

/-!
# Forward allocation for correction

The three transfers are ordinary RAM loops. They visit words in descending
order within each array and keep each word at its original relative offset.
Neither the reserved output nor the future correction workspace is scanned.
-/

namespace CVPRelease.CorrSpace

open LinftySVP.Algorithm (Program)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

/-- Scalar inputs other than dimensions and occurrence counts. -/
structure Plan where
  matrix : ℕ
  target : ℕ
  moves : ℕ
  cap : ℕ
  roots : ℕ
  free : ℕ

namespace Plan

def base (p : Plan) (n R : ℕ) := p.free + R*n
def current (p : Plan) (n K R : ℕ) := p.base n R + (K+1) + 10 + (K+1)*n
def x (p : Plan) (n K R : ℕ) := p.current n K R + n
def y (p : Plan) (m n K R : ℕ) := p.x n K R + m*n
def gap (p : Plan) (m n K R : ℕ) := p.y m n K R + m
def table (p : Plan) (m n K R : ℕ) := p.gap m n K R + n
def stop (p : Plan) (m n K R : ℕ) := p.table m n K R + K*n

def config (p : Plan) (m n K R : ℕ) : CorrInit.Config :=
  ⟨p.base n R, p.x n K R, p.y m n K R, p.table m n K R, p.cap⟩

theorem cp_eq (p : Plan) (m n K R : ℕ) :
    (p.config m n K R).cp (K+1) n = p.current n K R := rfl

theorem up_eq (p : Plan) (m n K R : ℕ) :
    (p.config m n K R).up n = p.gap m n K R := Nat.add_sub_cancel ..

end Plan

/-- Copy the seven pass-through arguments. Register 8 starts with a literal. -/
def passOps : Ops :=
  [.const ⟨8, by decide⟩ 0,
   .add ⟨100, by decide⟩ ⟨120, by decide⟩ ⟨8, by decide⟩,
   .add ⟨101, by decide⟩ ⟨121, by decide⟩ ⟨8, by decide⟩,
   .add ⟨106, by decide⟩ ⟨125, by decide⟩ ⟨8, by decide⟩,
   .add ⟨107, by decide⟩ ⟨126, by decide⟩ ⟨8, by decide⟩,
   .add ⟨108, by decide⟩ ⟨127, by decide⟩ ⟨8, by decide⟩,
   .add ⟨109, by decide⟩ ⟨128, by decide⟩ ⟨8, by decide⟩,
   .add ⟨110, by decide⟩ ⟨129, by decide⟩ ⟨8, by decide⟩]

/-- Reserve the survivors. Compute N, skip N scores, ten descriptor
and control cells, N coefficient rows, and the current point. -/
def reserveOps : Ops :=
  [.mul ⟨102, by decide⟩ ⟨128, by decide⟩ ⟨121, by decide⟩,
   .add ⟨102, by decide⟩ ⟨129, by decide⟩ ⟨102, by decide⟩,
   .const ⟨8, by decide⟩ 1,
   .add ⟨9, by decide⟩ ⟨125, by decide⟩ ⟨8, by decide⟩,
   .add ⟨103, by decide⟩ ⟨102, by decide⟩ ⟨9, by decide⟩,
   .const ⟨8, by decide⟩ 10,
   .add ⟨103, by decide⟩ ⟨103, by decide⟩ ⟨8, by decide⟩,
   .mul ⟨9, by decide⟩ ⟨9, by decide⟩ ⟨121, by decide⟩,
   .add ⟨103, by decide⟩ ⟨103, by decide⟩ ⟨9, by decide⟩,
   .add ⟨103, by decide⟩ ⟨103, by decide⟩ ⟨121, by decide⟩]

/-- Leave one row for the initializer between the target and stored moves. -/
def endOps : Ops :=
  [.mul ⟨9, by decide⟩ ⟨120, by decide⟩ ⟨121, by decide⟩,
   .add ⟨104, by decide⟩ ⟨103, by decide⟩ ⟨9, by decide⟩,
   .add ⟨105, by decide⟩ ⟨104, by decide⟩ ⟨120, by decide⟩,
   .add ⟨105, by decide⟩ ⟨105, by decide⟩ ⟨121, by decide⟩,
   .mul ⟨9, by decide⟩ ⟨125, by decide⟩ ⟨121, by decide⟩,
   .add ⟨111, by decide⟩ ⟨105, by decide⟩ ⟨9, by decide⟩]

def setupText : Text := .seq (block passOps) (.seq (block reserveOps) (block endOps))

/-- Two factors of the length, the destination pointer, and the source
pointer. The target uses the literal one just placed in register 8. -/
def cursors (a b d s : Fin 256) : Ops :=
  [.const ⟨8, by decide⟩ 1,
   .mul ⟨9, by decide⟩ a b,
   .mul ⟨10, by decide⟩ d ⟨8, by decide⟩,
   .mul ⟨11, by decide⟩ s ⟨8, by decide⟩]

def copyText (a b d s : Fin 256) : Text :=
  .seq (block (cursors a b d s)) (CorrInit.rowLoop true)

def matrixText := copyText ⟨120, by decide⟩ ⟨121, by decide⟩ ⟨103, by decide⟩ ⟨122, by decide⟩
def targetText := copyText ⟨120, by decide⟩ ⟨8, by decide⟩ ⟨104, by decide⟩ ⟨123, by decide⟩
def movesText := copyText ⟨125, by decide⟩ ⟨121, by decide⟩ ⟨105, by decide⟩ ⟨124, by decide⟩

/-- The closed text has no dependence on any input, size or address. -/
def spaceText : Text := .seq setupText (.seq matrixText (.seq targetText movesText))
def spaceProgram : ℕ → Program := CorrInit.program spaceText

def ticks (m n K : ℕ) := 24 + (CorrInit.replaceTicks (m*n) +
  (CorrInit.replaceTicks m + CorrInit.replaceTicks (K*n)))

def setupWrites : Finset ℕ := CorrInit.scratch ∪ rg 100 12

def writes (p : Plan) (m n K R : ℕ) : Finset ℕ :=
  setupWrites ∪ (CorrInit.rowWrites (p.x n K R) (m*n) ∪
    (CorrInit.rowWrites (p.y m n K R) m ∪ CorrInit.rowWrites (p.table m n K R) (K*n)))

theorem mem_setupWrites {i : ℕ} :
    i ∈ setupWrites ↔ ((8 ≤ i ∧ i < 14) ∨ i = 256) ∨ 100 ≤ i ∧ i < 112 := by
  simp only [setupWrites, Finset.mem_union, CorrInit.mem_scratch, mem_rg]

theorem mem_writes {p : Plan} {m n K R i : ℕ} :
    i ∈ writes p m n K R ↔ ((8 ≤ i ∧ i < 14) ∨ i = 256) ∨ (100 ≤ i ∧ i < 112) ∨
      (p.x n K R ≤ i ∧ i < p.gap m n K R) ∨
      (p.table m n K R ≤ i ∧ i < p.stop m n K R) := by
  simp only [writes, Finset.mem_union, mem_setupWrites, CorrInit.mem_rowWrites,
    Plan.gap, Plan.y, Plan.stop]
  omega

theorem clean : RSA.Machine.Primitives.coinFree (lowered spaceText) = true := rfl
theorem size : (lowered spaceText).size = 66 := rfl
theorem length (pc : ℕ) : (spaceProgram pc).length = 66 := rfl

theorem ticks_eq (m n K : ℕ) : ticks m n K = 45 + 8*(m*n + m + K*n) := by
  unfold ticks CorrInit.replaceTicks CorrInit.rowTicks
  omega

#print axioms spaceText
#print axioms spaceProgram
#print axioms clean
#print axioms ticks_eq

end CVPRelease.CorrSpace
