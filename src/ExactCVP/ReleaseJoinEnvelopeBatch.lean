import ExactCVP.ReleaseJoinEnvelopeGrid

/-!
# Pathwise sums for the physical calls in a grid scan

The entries may come from different histories. No independence between
the tapes, the resident data and the locations of the calls is needed.
A second interface propagates pointer bounds from the first free word
and an allowance for any allocation by surrounding code.
-/

namespace CVPRelease.JoinEnvelope

open CVP.Parameters (Schedule Cost HasRate Fits gamma beta)
open LinftySVP.Algorithm (Program State)
open LinftySVP.Algorithm.Structured (At)
open Spec (Basis Coeff cvpBits)
open GroupGate (Data Input jointProgram Joint)
open LinkRate (addressBits_rate)

variable {m n L k : ℕ} {c : Schedule} {ρ δ : ℝ} {S P : Program} {U F : Cost}
  {A B : Basis m n} {t : Fin m → ℚ} {g : CVPBase.LLLState m n}
  {D : Fin k → Data m n} {s : Fin k → State}

/-- Per-entry requirements on the physical program and original words. -/
structure Ready (A : Basis m n) (t : Fin m → ℚ) (c : Schedule) (S : Program) (U : Cost)
    (P : Program) (D : Data m n) (s : State) : Prop where
  source : WarmInput A t c S U D
  input : Input D s.mem
  live : s.halted = false
  placed : At P s.pc (jointProgram s.pc)

/-- Pointwise bounds for every chosen tuple of supported exits. Each
segment stops at its own 770-instruction return before any caller step. -/
structure Batch (D : Fin k → Data m n) (s : Fin k → State)
    (P : Program) (c : Schedule) (F : Cost) (L : ℕ) : Prop where
  each : ∀ i, Contract (D i) P (s i) (warmFee c F P.length n L)
  charges : (∑ i, (D i).jointCharge (s i).mem P.length) ≤ gridFee c F P.length n L
  fuels : (∑ i, (D i).jointFuel) ≤ gridFee c F P.length n L
  growth : ∀ a : ∀ i, (D i).Draw,
    (∑ i, ((D i).next (a i) - (D i).p)) ≤ gridRoom c n L
  physical : ∃ μ : ∀ i, PMF (Flow.Exit (D i).Draw),
    (∀ i, Joint (D i) P (s i) (μ i) ∧ Flow.Segment P (s i) (warmFee c F P.length n L) (μ i)) ∧
    ∀ x : ∀ i, Flow.Exit (D i).Draw, (∀ i, x i ∈ (μ i).support) →
      (∀ i, Exit (D i) P (s i) (warmFee c F P.length n L) (x i).value (x i).state (x i).ticks) ∧
      (∑ i, (x i).ticks) ≤ gridFee c F P.length n L ∧
      (∑ i, ((x i).state.time - (s i).time)) ≤ gridFee c F P.length n L ∧
      (∑ i, ((GroupGate.observe (D i).u n (x i).state).next - (D i).p)) ≤ gridRoom c n L

theorem sum_le {f : Fin k → ℕ} {N price : ℕ} (count : k ≤ N) (cap : ∀ i, f i ≤ price) :
    (∑ i, f i) ≤ N * price := by
  calc
    _ ≤ ∑ _i : Fin k, price := Finset.sum_le_sum (fun i _ => cap i)
    _ = k * price := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right price count

theorem batch (h : InputBounds.Bounds B t S U g L) (ok : Regime.Valid c n)
    (count : k ≤ 2 * repetitions g.basis c)
    (ready : ∀ i, Ready g.basis t c S U P (D i) (s i))
    (ptr : ∀ i, (D i).p.size ≤ F n L) :
    Batch D s P c F L := by
  have num := count.trans (repetitions_le h c)
  have each (i) : Contract (D i) P (s i) (warmFee c F P.length n L) :=
    execute (ready i).input (ready i).live (ready i).placed
      ((ready i).source.cost h ok (ready i).input (ptr i) _)
  have growth (a : ∀ i, (D i).Draw) :
      (∑ i, ((D i).next (a i) - (D i).p)) ≤ gridRoom c n L :=
    sum_le num fun i => Nat.sub_le_iff_le_add'.mpr
      ((ready i).source.allocation h (ready i).input.layout.pos (a i))
  refine ⟨each,sum_le num (fun i => (each i).charge),
    sum_le num (fun i => (each i).fuel),growth,?_⟩
  choose μ joint seg _ exits using fun i => (each i).law
  refine ⟨μ,fun i => ⟨joint i,seg i⟩,?_⟩
  intro x hx
  have actual (i) := exits i (x i) (hx i)
  refine ⟨actual,sum_le num (fun i => (actual i).ticks),
    sum_le num (fun i => Nat.sub_le_iff_le_add'.mpr (actual i).clock),?_⟩
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (growth (fun i => (x i).value))
  rw [(actual i).observed]

/-- Binary width allowance after adding all possible join allocations.
F bounds only the external address contribution, in bits. -/
def pointerBits (c : Schedule) (F : Cost) : Cost := fun n L =>
  F n L + ShortBits.width (gridRoom c n L) + 1

theorem pointerBits_rate (fit : Fits c ρ δ) (hf : HasRate F 0) :
    HasRate (pointerBits c F) 0 := by
  unfold pointerBits
  simp only [ShortBits.width_eq]
  exact (hf.add (addressBits_rate (gridRoom_rate fit))).add CVP.Parameters.constant_one

/-- The initial pointer and possible allocations outside the join are
accounted for by base. A constant base suffices for contiguous calls.
The step inequality permits reclaiming space and depends on the real
frontier of some draw, never on a hypothetical successful allocation. -/
structure Progress (D : Fin k → Data m n) (base : Fin k → ℕ) : Prop where
  start : ∀ i, i.val = 0 → (D i).p ≤ base i
  step : ∀ i j, j.val = i.val+1 →
    ∃ a, (D j).p + base i ≤ (D i).next a + base j

theorem Progress.bound {base : Fin k → ℕ} {R : ℕ} (q : Progress D base)
    (incr : ∀ i a, (D i).next a ≤ (D i).p + R) (i : Fin k) :
    (D i).p ≤ base i + i.val * R := by
  cases k
  · exact Fin.elim0 i
  induction i using Fin.induction with
  | zero => simpa using q.start 0 rfl
  | succ j ih =>
    obtain ⟨a,ha⟩ := q.step j.castSucc j.succ rfl
    have next := incr j.castSucc a
    rw [Fin.val_succ,Nat.succ_mul]
    rw [Fin.val_castSucc] at ih
    omega

theorem propagated (h : InputBounds.Bounds B t S U g L) (count : k ≤ 2 * repetitions g.basis c)
    (ready : ∀ i, Ready g.basis t c S U P (D i) (s i))
    {base : Fin k → ℕ} (q : Progress D base) (width : ∀ i, (base i).size ≤ F n L) :
    ∀ i, (D i).p.size ≤ pointerBits c F n L ∧
      ∀ a, (D i).next a ≤ base i + gridRoom c n L ∧
        ((D i).next a).size ≤ pointerBits c F n L := by
  have num := count.trans (repetitions_le h c)
  have inc (i) := (ready i).source.allocation h (ready i).input.layout.pos
  intro i
  have words : (base i + gridRoom c n L).size ≤ pointerBits c F n L := by
    rw [pointerBits, ShortBits.width_eq]
    exact (Clear.bits_add_le ..).trans (Nat.add_le_add_right (Nat.add_le_add_right (width i) _) _)
  have le : (D i).p + warmRoom c n L ≤ base i + gridRoom c n L := by
    refine (Nat.add_le_add_right (q.bound inc i) _).trans ?_
    rw [Nat.add_assoc,← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (i.isLt.trans_le num)) _
  exact ⟨(Nat.size_le_size ((Nat.le_add_right ..).trans le)).trans words,
    fun a => ⟨(inc i a).trans le,(Nat.size_le_size ((inc i a).trans le)).trans words⟩⟩

/-- A uniform cumulative theorem indexed by the original CVP wire.
The full count comes from the chronological walk with its actual clock T.
The only width assumption concerns the outside contribution to addresses. -/
theorem cumulative (fit : Fits c ρ δ) (hf : HasRate F 0) (P Z : Program) (T : ℕ → ℕ) :
    let G := pointerBits c F
    HasRate G 0 ∧ HasRate (gridFee c G P.length) (1 - gamma c + beta c) ∧
    HasRate (gridRoom c) (1 - gamma c + beta c) ∧
    ∀ m n (B : Basis m n) (t : Fin m → ℚ) (S : Program) (U : Cost)
      (g : CVPBase.LLLState m n) (us : List (Coeff n)) (k : ℕ)
      (D : Fin k → Data m n) (s : Fin k → State) (base : Fin k → ℕ),
      let L := (cvpBits B t).length
      LinearIndependent ℚ B.col → Regime.main c n = true →
      g ∈ (Greedy.law B (Driver.rounds n) S U).support →
      k ≤ 2 * (hotTurns g.basis t c us Z T).length →
      (∀ i, Ready g.basis t c S U P (D i) (s i)) → Progress D base →
      (∀ i, (base i).size ≤ F n L) →
      Batch D s P c G L ∧
      ∀ i a, (D i).next a ≤ base i + gridRoom c n L ∧ ((D i).next a).size ≤ G n L := by
  have widths := pointerBits_rate fit hf
  refine ⟨widths,gridFee_rate fit widths _,gridRoom_rate fit,?_⟩
  intro m n B t S U g us k D s base L ind main hg count ready q width
  rw [hotTurns_length] at count
  have h := InputBounds.of_support ind t hg
  have ptr := propagated h count ready q width
  exact ⟨batch h (Regime.runs_iff.mp main) count ready (fun i => (ptr i).1),
    fun i => (ptr i).2⟩

end CVPRelease.JoinEnvelope
