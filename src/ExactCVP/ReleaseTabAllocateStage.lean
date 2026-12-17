import ExactCVP.ReleaseTabAllocateForest

/-! A common bound for variable-length forests and a deterministic
continuation of a stochastic stage. Each branch keeps its own actual
time and exact selection result. -/

namespace CVPRelease.TabAllocate

open LinftySVP.Algorithm (Memory Program State run addressBits bits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (TableAt RowAt ExactRun)
open TableRows (distinct select score margin)
open TabSelect (Scalars Buffers Represents answer dataWidth digits)

open FlagImage (Stage)
open CVPRelease.Flow (Exit)

theorem digits_mono {x y : ℕ} (le : x ≤ y) : digits x ≤ digits y := by
  rw [TabSelect.digits_eq, TabSelect.digits_eq]
  exact Nat.size_le_size le

theorem time_mono {F G pc L u U w W : ℕ} (m l : ℕ)
    (hf : F ≤ G) (hp : pc ≤ L) (hu : u ≤ U) (hw : w ≤ W) :
    timeBound F pc m l u w ≤ timeBound G L m l U W := by
  have du := digits_mono hu
  have col := Nat.mul_le_mul_right l (Nat.add_le_add_right hw 1)
  have addr : address F pc l u ≤ address G L l U := by
    have := digits_mono hf
    have := digits_mono hp
    unfold address
    omega
  have word : wordLimit F pc m l u w ≤ wordLimit G L m l U W := by
    unfold wordLimit TabSelect.wordBound
    omega
  have row : rate m l w (digits u) ≤ rate m l W (digits U) := by
    rw [rate_eq, rate_eq]
    omega
  rw [time_formula, time_formula]
  exact Nat.mul_le_mul (Nat.add_le_add_right hu 1) (Nat.mul_le_mul
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ addr) _)
      (Nat.pow_le_pow_left (Nat.add_le_add_right word _) _)) row)

variable {m l u w : ℕ} {D : Bases} {c : Scalars} {s v : Memory}
    {X : IntTable m l} {y : Fin m → ℤ} {xs : List (Coeff l)}
    {A : Basis m l} {t : Fin m → ℚ} {qSq : ℚ}

variable {P : Program} {a z : State} {i j F L U : ℕ}

theorem Execution.within (e : Execution P D c X y A t qSq xs a z j)
    (hf : D.free ≤ F) (hp : a.pc ≤ L) (hu : xs.length ≤ U)
    (hw : TabSelect.Bounds c X y xs w) :
    FlagImage.Local P a z (timeBound F L m l U w) := by
  have le := time_mono m l hf hp hu (TabSelect.dataWidth_le_iff.mpr hw)
  obtain ⟨k, bound, path⟩ := e.local_run.run
  exact ⟨⟨k, bound.trans le, path⟩, e.time.trans (Nat.add_le_add_left le _), e.path.live⟩

/-- A quota may be used for uniform pricing. Only resident data words
and the actual count are used by the text, even on very short branches. -/
structure Ready (P : Program) (c : Scalars) (X : IntTable m l) (y : Fin m → ℤ)
    (F L U w : ℕ) (xs : List (Coeff l)) (a : State) : Prop where
  live : a.halted = false
  site : At P a.pc (program a.pc)
  pc : a.pc ≤ L
  count : xs.length ≤ U
  data : TabSelect.Bounds c X y xs w
  resident : ∃ D : Bases, D.free ≤ F ∧ Below D m l xs.length ∧ Input D c X y xs a.mem

def Returned (P : Program) (c : Scalars) (X : IntTable m l) (y : Fin m → ℤ)
    (A : Basis m l) (t : Fin m → ℚ) (qSq : ℚ) (zs : List (Coeff l)) (z : State) : Prop :=
  TrimRAM.readRows l z.mem = zs ∧ z.mem 41 = (zs.length : ℤ) ∧
  ∃ D a xs j, Execution P D c X y A t qSq xs a z j ∧
    zs = select (score A t) (margin c.n₀ qSq) xs ∧
    z.time ≤ a.time + timeBound D.free a.pc m l xs.length (dataWidth c X y xs)

/-- Postcomposition maps the entire law, including empty outcomes.
The state-dependent width and count allowance is used only in the proof. -/
theorem stage {p : PMF (List (Coeff l))} {μ : PMF (Exit (List (Coeff l)))}
    (start : Stage P a i p (Ready P c X y F L U w) μ)
    (rep : Represents c X y A t qSq) :
    ∃ ν, Stage P a (i + timeBound F L m l U w)
      (p.map (select (score A t) (margin c.n₀ qSq)))
      (Returned P c X y A t qSq) ν := by
  apply start.next
  intro b _ ready
  obtain ⟨D, hf, below, input⟩ := ready.resident
  obtain ⟨z, j, e⟩ := placed below input rep ready.live ready.site
  exact ⟨z, e.within hf ready.pc ready.count ready.data,
    e.value.read, e.value.count, D, b.state, b.value, j, e, rfl, e.time⟩

#print axioms time_mono
#print axioms Execution.within
#print axioms stage

end CVPRelease.TabAllocate
