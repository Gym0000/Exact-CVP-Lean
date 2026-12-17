import ExactCVP.ReleaseMoveOneDispatch

/-! # A charged sequence with one continuation per supported random exit -/

namespace CVPRelease.MoveOne

open LinftySVP.Algorithm (Memory Program State run WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open MatVec (Mat)
open MoveInit (q)
open CVPRelease.Flow (Exit Segment)
open CVP.Parameters (Cost)

variable {P b o m n h u : ℕ} {e : ℤ} {X : Mat m n} {A : Basis m n}
  {H S : Program} {s v : State} {x : NetTape.Tape n h}
  {ρ : ℝ} {ν : PMF (Exit (Coeff n))} {τ : Cost} {j : Exit (Coeff n)}
  {μ : PMF (Exit (NetTape.Tape n h))} {y : Exit (NetTape.Tape n h)}
  {κ : Exit (NetTape.Tape n h) → PMF (Exit (Coeff n))}

/-- A common service allowance, based only on the original inputs. -/
noncomputable def serviceCost (S : Program) (τ : Cost) (A : Basis m n) (X : Mat m n)
    (e : ℤ) (P h pc o u : ℕ) :=
  IssuedClip.dispatchPrice S τ A X e h (p P m n h) (pc+355) o u

/-- The observation fuel and the elapsed time have different units. -/
noncomputable def fuel (S : Program) (τ : Cost) (A : Basis m n) (X : Mat m n)
    (e : ℤ) (P h pc o u : ℕ) :=
  MoveInit.totalTicks n h + (19 + serviceCost S τ A X e P h pc o u)

noncomputable def cost (S : Program) (τ : Cost) (A : Basis m n) (X : Mat m n)
    (e : ℤ) (P h pc o u : ℕ) :=
  MoveInit.totalCost P n h pc + fee P m n h u e (pc+336) + serviceCost S τ A X e P h pc o u

/-- Retain the actual stopping times, including both the adapter and the dispatch. -/
noncomputable def joined (μ : PMF (Exit (NetTape.Tape n h)))
    (κ : Exit (NetTape.Tape n h) → PMF (Exit (Coeff n))) :=
  Flow.sequence μ (fun y => (κ y).map (Exit.after 19))

structure Chain (H S : Program) (s : State) (P b o u h : ℕ) (e : ℤ) (X : Mat m n)
    (A : Basis m n) (τ : Cost) (μ : PMF (Exit (NetTape.Tape n h)))
    (κ : Exit (NetTape.Tape n h) → PMF (Exit (Coeff n))) : Prop where
  draw : MoveInit.DrawRun H s P A h μ
  next : ∀ y ∈ μ.support, ∃ v, Bridge H S s P b o u e X A y v ∧
    Dispatch H S v P b o u h e X A τ (NetTape.prepare A h y.value) (κ y)

theorem Chain.segment (g : Chain H S s P b o u h e X A τ μ κ) :
    Segment H s (fuel S τ A X e P h s.pc o u) (joined μ κ) := by
  apply g.draw.segment.seq
  intro y hy
  obtain ⟨_,f,d⟩ := g.next y hy
  have tail := d.delivered.physical.prepend f.paid.law
  rw [f.pc] at tail
  exact tail

theorem mem_joined :
    j ∈ (joined μ κ).support ↔ ∃ y ∈ μ.support, ∃ t ∈ (κ y).support,
      (t.after 19).after y.ticks = j := by
  simp only [joined,Flow.sequence,PMF.map_comp,PMF.mem_support_bind_iff,
    PMF.mem_support_map_iff,Function.comp_apply]

/-- A single physical exit keeps both earlier breakpoints and the true
branch trace, even for a truncated reply. -/
def Path (H S : Program) (s : State) (P b o u h : ℕ) (e : ℤ) (X : Mat m n)
    (A : Basis m n) (τ : Cost) (j : Exit (Coeff n)) : Prop :=
  ∃ (y : Exit (NetTape.Tape n h)) (v : State) (ξ : PMF (Exit (Coeff n))) (t : Exit (Coeff n)), Bridge H S s P b o u e X A y v ∧
    Dispatch H S v P b o u h e X A τ (NetTape.prepare A h y.value) ξ ∧
    t ∈ ξ.support ∧ (t.after 19).after y.ticks = j

/-- The decomposition witnesses are mathematical couplings of actual runs.
They are absent from both the code and the entry conditions. -/
structure Run (H S : Program) (s : State) (P b o u h : ℕ) (e : ℤ) (X : Mat m n)
    (A : Basis m n) (τ : Cost) (ν : PMF (Exit (Coeff n))) : Prop where
  entry : Entry P b o u h e X s.mem
  full : LinearIndependent ℚ A.col
  well : WellFormed s
  segment : Segment H s (fuel S τ A X e P h s.pc o u) ν
  coupled : ∃ μ κ, Chain H S s P b o u h e X A τ μ κ ∧ ν = joined μ κ

theorem Run.path (g : Run H S s P b o u h e X A τ ν) (hj : j ∈ ν.support) :
    Path H S s P b o u h e X A τ j := by
  obtain ⟨μ,κ,f,rfl⟩ := g.coupled
  obtain ⟨y,hy,t,ht,rfl⟩ := mem_joined.mp hj
  obtain ⟨v,b,d⟩ := f.next y hy
  exact ⟨y,v,κ y,t,b,d,ht,rfl⟩

/-- Starting at the first instruction of the random initializer, compose
under the same host and the same remaining observation budget. -/
theorem physical (hs : Spec.ExactSVP S ρ) (full : LinearIndependent ℚ A.col)
    (pos : 0 < e) (rep : QueryRAM.Represents X e A) (entry : Entry P b o u h e X s.mem)
    (live : s.halted = false) (well : WellFormed s) (site : At H s.pc (code s.pc S)) :
    ∃ ν, Run H S s P b o u h e X A (Rect.cost hs) ν := by
  classical
  obtain ⟨μ,g⟩ := MoveInit.physical A entry.arena.high entry.first live (parts site).1
  have obtainNext (y : Exit (NetTape.Tape n h)) :
      ∃ ξ, y ∈ μ.support → ∃ v, Bridge H S s P b o u e X A y v ∧
        Dispatch H S v P b o u h e X A (Rect.cost hs) (NetTape.prepare A h y.value) ξ := by
    by_cases hy : y ∈ μ.support
    · obtain ⟨v,f⟩ := handoff entry well site g hy
      obtain ⟨ξ,d⟩ := f.ready.classify hs full pos rep
      exact ⟨ξ,fun _ => ⟨v,f,d⟩⟩
    · exact ⟨PMF.pure ⟨0,y.state,0⟩,fun hy' => (hy hy').elim⟩
  choose κ valid using obtainNext
  have link : Chain H S s P b o u h e X A (Rect.cost hs) μ κ := ⟨g,valid⟩
  exact ⟨joined μ κ,entry,full,well,link.segment,μ,κ,link,rfl⟩

#print axioms physical

end CVPRelease.MoveOne
