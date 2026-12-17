import ExactCVP.ReleasePivotGeometry
import ExactCVP.ReleasePivotSize
import ExactCVP.ReleasePivotPrefix

/-!
# From the resident C5 matrix to the full suffix pivot

The code writes just the active matrix in C5 order. The indexing equation
below reads the actual pivot block from these cells. The two identity
extensions are logical indexing operations and do not incur RAM stores.
-/

namespace CVPRelease.Pivot

open CVP.FlagBasis GS InnerProductSpace
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (Stored addr)
open LinftySVP.Layered.Main.Impl.ReduceBasis.Completion
  (Layout Ports requiredWidth magnitude stepBound writes)
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {w : Window} {n a : ℕ} {m : LinftySVP.Algorithm.Memory}

/-- The fixed resident program has the exact C5 write prefix and resource
bounds, also when the rank is zero or the initial vector starts with zeros. -/
theorem completion_runs (l : Layout w a) (x : Fin a → ℤ) (port : Ports l x m)
    (wide : requiredWidth a (magnitude x) ≤ (w.env 0).width) :
    Runs w C5Text.code m (stepBound a (magnitude x).size) (writes l.mat a)
      (fun u => Ports l x u ∧ Stored u l.mat (C5.completion x)) := by
  obtain ⟨u,k,path,cost,fr,keep,st⟩ := Impl.ReduceBasis.Completion.run l x port wide
  exact ⟨u,k,path,cost,⟨keep,st⟩,fr,completion_prefix l.matrixAbove port.rank port.matrix path⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : (Fin n → ℝ) →ₗ[ℝ] E) (S : Submodule ℝ E) {R : ℝ}

/-- Identify the existential matrix in `HKZBlock.machine` using the unique
return memory and the row-major representation theorem for the same text. -/
theorem machine_block [NeZero a] (ha : a ≤ n) (x : Fin a → ℤ) (hx : x 0 ≠ 0)
    (short : ‖Sᗮ.starProjection (blockMap a f (fun i => (x i : ℝ)))‖ ≤ R)
    (hold : ∀ i, ‖gs S (column f) i‖ ≤ R)
    (l : Layout w a) (port : Ports l x m)
    (wide : requiredWidth a (magnitude x) ≤ (w.env 0).width) :
    Runs w C5Text.code m (stepBound a (magnitude x).size) (writes l.mat a)
      (fun u => Ports l x u ∧ Stored u l.mat (C5.completion x) ∧
        ∀ i, ‖gs S (column (transform f (restore n (C5.completion x)))) i‖ ≤ R) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [column_append (a := a) (b := b)] at hold
  obtain ⟨u,k,D,path,cost,fr,keep,stored,_,_,bound⟩ :=
    HKZBlock.machine x (blockMap a f) S hx (column f ∘ Fin.natAdd a : Fin b → E)
      short hold l port wide
  obtain ⟨v,j,checked,_,⟨_,exactD⟩,_,pre⟩ := completion_runs l x port wide
  obtain ⟨rfl,rfl⟩ := steps_unique path checked
  have eq : D = C5.completion x := by
    ext i j
    exact (stored i j).symm.trans (exactD i j)
  subst D
  refine ⟨u,k,path,cost,⟨keep,exactD,?_⟩,fr,pre⟩
  rw [transform_append]
  exact bound

variable (z : Fin n → ℤ)

/-- Read a pivot entry directly from the actual memory, with the two
permutations distinguished in the row-major address. -/
theorem stored_pivot {p : ℕ} {u : LinftySVP.Algorithm.Memory} (st : Stored u p (C5.completion (input z)))
    (i j : Fin (active z)) :
    u (addr p (active z) (oldOrder i).val (newOrder j).val) =
      pivot z (Fin.castLE (active_le z) i) (Fin.castLE (active_le z) j) :=
  (st _ _).trans (pivot_apply z i j).symm

/-- Geometry and computation on the very same extracted vector. The only
memory premises are the standard C5 layout, input ports, and word width. -/
theorem machine (short : ‖Sᗮ.starProjection (f (fun i => (z i : ℝ)))‖ ≤ R)
    (hold : ∀ i, ‖gs S (column f) i‖ ≤ R)
    (l : Layout w (active z)) (port : Ports l (input z) m)
    (wide : requiredWidth (active z) (magnitude (input z)) ≤ (w.env 0).width) :
    Runs w C5Text.code m (stepBound (active z) (magnitude (input z)).size)
      (writes l.mat (active z)) (fun u =>
        Ports l (input z) u ∧ Stored u l.mat (C5.completion (input z)) ∧
        (∀ i j : Fin (active z),
          u (addr l.mat (active z) (oldOrder i).val (newOrder j).val) =
            pivot z (Fin.castLE (active_le z) i) (Fin.castLE (active_le z) j)) ∧
        IsUnit (pivot z).det ∧ ∀ i, ‖gs S (column (transform f (pivot z))) i‖ ≤ R) := by
  by_cases hz : z = 0
  · refine (completion_runs l _ port wide).result fun _ _ h =>
      ⟨h.1,h.2,stored_pivot z h.2,pivot_unit z,?_⟩
    rw [hz, pivot_zero, transform_one]
    exact hold
  let _ : NeZero (active z) := ⟨(active_pos hz).ne'⟩
  have h := machine_block f S (active_le z) (input z) (input_first hz)
    (R := R) (by rwa [blockMap_input]) hold l port wide
  refine h.result fun u _ ⟨keep,st,bound⟩ =>
    ⟨keep,st,stored_pivot z st,pivot_unit z,?_⟩
  rwa [pivot_eq]

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

/-- In arbitrary caller code the charged time, operand bounds, physical writes
and output all concern this single execution. The fee uses the original input. -/
theorem placed_machine (short : ‖Sᗮ.starProjection (f (fun i => (z i : ℝ)))‖ ≤ R)
    (hold : ∀ i, ‖gs S (column f) i‖ ≤ R)
    (l : Layout w (active z)) (port : Ports l (input z) m)
    (wide : requiredWidth n (magnitude z) ≤ (w.env 0).width)
    (P : LinftySVP.Algorithm.Program) (s : LinftySVP.Algorithm.State) (hm : s.mem = m) (live : s.halted = false)
    (atCode : At P s.pc (fragment ctl (lowered C5Text.code) s.pc))
    (L : ℕ) (room : s.pc + (lowered C5Text.code).size ≤ L) :
    ∃ y : LinftySVP.Algorithm.State, ∃ k, y.pc = s.pc + (lowered C5Text.code).size ∧ y.halted = false ∧
      Span w L P s y k ∧ k ≤ C5.arithmeticFee (C5.zwidth z) ∧
      y.time ≤ s.time + w.unit L * C5.arithmeticFee (C5.zwidth z) ∧
      WritePrefix P s k (writes l.mat (active z)) ∧
      SameOutside (writes l.mat (active z)) s.mem y.mem ∧
      Ports l (input z) y.mem ∧ Stored y.mem l.mat (C5.completion (input z)) ∧
      IsUnit (pivot z).det ∧ ∀ i, ‖gs S (column (transform f (pivot z))) i‖ ≤ R := by
  obtain ⟨u,k,path,cost,⟨keep,st,_,unit,bound⟩,fr,pre⟩ :=
    machine f S z short hold l port ((width_input_le z).trans wide)
  obtain ⟨y,mem,pc,running,sp⟩ := path s hm
  have trace := sp P live atCode L room
  have price := cost.trans (stepBound_input_le z)
  refine ⟨y,k,pc,running live,trace,price,
    trace.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ price) _),
    pre P s hm live atCode,?_,?_,?_,unit,bound⟩
  · rwa [hm, mem]
  · rwa [mem]
  · rwa [mem]

#print axioms C5Text.code
#print axioms completion_runs
#print axioms machine_block
#print axioms stored_pivot
#print axioms machine
#print axioms placed_machine

end CVPRelease.Pivot
