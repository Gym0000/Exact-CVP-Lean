import ExactCVP.ReleaseRootReturnCalls

/-! # Uniform charges without a root-count input

Use the forest's own reservation and cursor invariants for the adapter.
For the existing consumer, take the largest of its prices on reachable
returns. Only a proof needs that maximum. It does not occur in the text.
-/
namespace CVPRelease.RootReturn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagImage (Local Stage)
open Spec (Basis Coeff)
open ScoreRAM (clearedX clearedV)
open CVPBase.Distance (denominator)

open ForestLoop (Batch Ready cursor)
open CVPRelease.Flow (Exit Segment)

variable {m H k b : ℕ} {P : Program} {s z : State} {v : Memory}
    {t : Batch} {D : Data m t.n} {xs : List t.Row}

/-- Uniform in placement and in every random choice in the batch.
Arguments to charge are bit lengths. -/
def adapterFee (D : Data m t.n) (H k : ℕ) :=
  fee H (D.loadWidth t.base t.slots (t.last k))

theorem adapter_bound (D : Data m t.n) (H : ℕ) (h : Ready t v k 0 xs z) :
    fee H (D.loadWidth t.base xs.length (cursor z)) ≤ adapterFee (t:=t) D H k := by
  have length : xs.length ≤ t.slots := by simpa using h.room
  have sz := Nat.size_le_size length
  have addr := Nat.size_le_size h.upper
  apply charge_mono _ le_rfl
  unfold Data.loadWidth
  omega

theorem both_bound (D : Data m t.n) (H : ℕ) (h : Ready t v k 0 xs z) :
    fee H D.width + fee H (D.loadWidth t.base xs.length (cursor z)) ≤
      2 * charge (D.width + t.base.size + t.slots.size + (t.last k).size)
        (addressBits (H+14)) := by
  rw [two_mul]
  exact Nat.add_le_add (charge_mono (by omega) le_rfl) (adapter_bound D H h)

theorem finite_step (P : Program) (s : State) :
    (LinftySVP.Algorithm.step P s).support.Finite := by
  unfold LinftySVP.Algorithm.step FasterSVP.RAM.step
  split
  · rw [PMF.support_pure]
    exact Set.finite_singleton _
  cases P[s.pc]? with
  | none => rw [PMF.support_pure]; exact Set.finite_singleton _
  | some i =>
    cases i <;> first
      | rw [PMF.support_pure]; exact Set.finite_singleton _
      | rw [PMF.support_map]; exact (Set.toFinite _).image _

theorem finite_run (P : Program) (s : State) (j : ℕ) : (run P j s).support.Finite := by
  induction j generalizing s with
  | zero =>
    change (PMF.pure s).support.Finite
    rw [PMF.support_pure]
    exact Set.finite_singleton _
  | succ j ih =>
    change ((LinftySVP.Algorithm.step P s).bind (run P j)).support.Finite
    rw [PMF.support_bind]
    exact (finite_step P s).biUnion fun a _ => ih a

variable {α : Type} {μ : PMF (Exit α)}

/-- A paid segment has only finitely many physical return states,
including when its abstract labels have infinite support. -/
theorem finite_states (h : Segment P s b μ) : (Exit.state '' μ.support).Finite := by
  have all : (⋃ i ∈ Set.Iic b, (run P i s).support).Finite :=
    (Set.finite_Iic b).biUnion fun i _ => finite_run P s i
  apply all.subset
  rintro _ ⟨e,he,rfl⟩
  exact Set.mem_biUnion (h.bounded e he) (h.physical e he)

noncomputable def maxBill (μ : PMF (Exit α)) (price : State → ℕ) :=
  sSup (price '' (Exit.state '' μ.support))

theorem le_maxBill (h : Segment P s b μ) (price : State → ℕ) (e : Exit α)
    (he : e ∈ μ.support) : price e.state ≤ maxBill μ price :=
  le_csSup ((finite_states h).image price).bddAbove ⟨_,⟨e,he,rfl⟩,rfl⟩

theorem maxBill_le (price : State → ℕ) (bound : ∀ e ∈ μ.support, price e.state ≤ b) :
    maxBill μ price ≤ b := by
  apply csSup_le ((μ.support_nonempty.image Exit.state).image price)
  rintro _ ⟨_,⟨e,he,rfl⟩,rfl⟩
  exact bound e he

#print axioms both_bound
#print axioms finite_states
#print axioms le_maxBill
#print axioms maxBill_le

end CVPRelease.RootReturn
