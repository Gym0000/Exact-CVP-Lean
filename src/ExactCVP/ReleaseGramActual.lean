import ExactCVP.ReleaseGramRAM
import ExactCVP.ReleaseLevelFields
import ExactCVP.ReleaseDenomRAM

/-!
# Polynomial uniform cost for the physical integer projection table

The machine takes two pointers, shape and the original cleared columns.
It never receives a minor or a bit budget. The determinant estimate is
used at all stages simultaneously, also for a target outside the span.
-/
namespace CVPRelease.GramActual

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main
open GramCore GramRAM
open RSA.RAM.Lib.Compose (Runs)

variable {m n w q p : ℕ} {W : Window} {s : LinftySVP.Algorithm.State} {P : LinftySVP.Algorithm.Program}
    {A : Data m n} {t : Column m}

def field (m n w : ℕ) := w + (n+1)*(n+1) + (n+1)*(m+2*w) + 1

theorem field_eq (m n w : ℕ) : field m n w = w + GramInteger.storeBits m n w := by
  rw [field,GramInteger.storeBits_eq,pow_two]
  omega

theorem fits (ind : LinearIndependent ℚ (basis A).col) (small : Small w A t) (k : ℕ) :
    ScaleFits (field m n w) (GramCore.run A t k) := by
  have all := GramInteger.run_bounded (B:=w) ind small.1 small.2 k
  rw [field_eq]
  exact ⟨all.denom.trans (Nat.le_add_left ..),fun i j =>
    (all.cols i j).trans (Nat.le_add_left ..),fun j => (all.target j).trans (Nat.le_add_left ..)⟩

theorem stages (ind : LinearIndependent ℚ (basis A).col) (small : Small w A t)
    (enough : 3*field m n w ≤ W.width) : AtCuts W A t := by
  intro i
  exact ⟨_, small.widen (by rw [field_eq]; omega),fits ind small i.val,enough⟩

structure Computed (p q w : ℕ) (A : Data m n) (t : Column m) (u : LinftySVP.Algorithm.Memory) : Prop where
  exactTable : Snapshot p q A t (GramCore.run A t n) n u
  magnitude : ScaleFits (field m n w) (GramCore.run A t n)
  control : u ctl = 1

theorem program (lay : GramLayout W p q m n) (input : FullInput p q A t s.mem)
    (ind : LinearIndependent ℚ (basis A).col) (small : Small w A t)
    (wide : 3*field m n w ≤ W.width) (live : s.halted = false)
    (here : At P s.pc (fullProgram s.pc)) :
    Runs W fullText s.mem (fullTicks m n) (fullWrites p m n) (Computed p q w A t) ∧
    ∃ u, Placed W P s u fullText (fullTicks m n) (fullWrites p m n) (Computed p q w A t) ∧
      LinftySVP.Algorithm.run P (fullTicks m n) s = PMF.pure u ∧ u.pc = s.pc+85 ∧ u.halted = false ∧
      u.time ≤ s.time + W.unit (s.pc+85)*fullTicks m n ∧
      (LinftySVP.Algorithm.WellFormed s → u.peak ≤ s.peak + 2*(W.unit (s.pc+85)*fullTicks m n)) ∧
      u.mem 214 = (GramCore.run A t n).denom ∧
      Packed u.mem p (GramCore.run A t n).cols (GramCore.run A t n).target ∧
      Packed u.mem q A t := by
  have spare : w ≤ (W.env 0).width := by
    rw [field_eq] at wide
    simp only [Window.env]
    omega
  obtain ⟨u,execution,result⟩ := full_of_cuts lay input small spare (stages ind small wide)
  have post : Computed p q w A t u := ⟨result.final,fits ind small n,result.control⟩
  obtain ⟨z,h⟩ := place execution post live here
  have len : s.pc + (lowered fullText).size ≤ s.pc + 85 := le_rfl
  have done := h.result.exactTable
  exact ⟨execution.runs post,z,h,h.run_eq,h.pc,h.live,h.time_bound len,h.peak_bound len,
    done.denom,done.ys,done.xs⟩

theorem cleared {x : LinftySVP.Algorithm.Memory} {B : Spec.Basis m n} {v : Fin m → ℚ} {a : ℕ}
    (data : DenomRAM.Prepared B v a x) :
    Small (Spec.cvpBits B v).length (GramScale.columns B v) (GramScale.rhs B v) := by
  constructor
  · intro j i
    have h := data.width.2 (Fin.castAdd m
      (⟨i.val*n+j.val,CVPRelease.Edge.flat_bound i j⟩ : Fin (m*n)))
    change LinftySVP.Algorithm.bits (x (a+(i.val*n+j.val))) ≤ _ at h
    rw [← Nat.add_assoc, data.matrix v 0 i j] at h
    exact h
  · intro i
    have h := data.width.2 (i.natAdd (m*n))
    change LinftySVP.Algorithm.bits (x (a+(m*n+i.val))) ≤ _ at h
    rw [← Nat.add_assoc, data.left i] at h
    exact h

#print axioms field
#print axioms stages
#print axioms program
#print axioms cleared
end CVPRelease.GramActual
