import ExactCVP.ReleaseSearchFork

/-! # Both physical paths lead to the same selected-row interface -/
noncomputable section
namespace CVPRelease.SearchFork
open LinftySVP.Algorithm (Program State)
open CVP.Parameters (Schedule Cost HasRate)
open Spec (Basis Coeff cvpBits)
open FlagImage (Local Stage Budget)
open Greedy (Tapes replay)
open CVPRelease.Flow (Exit)
open LinkRate (const_rate)

variable {r : Arms} {H S Z : Program} {U : Cost} {T : ℕ → ℕ} {c : Schedule}
    {m n pc F : ℕ} {b : Budget} {A : Basis m n} {t : Fin m → ℚ}
    {x : Tapes n} {s : State}

def reached (pc L F : ℕ) (U : Tiny.Change n) (v : Coeff n) (s : State) : Prop :=
  s.pc = pc ∧ Output L F U v s

/-- The two subprograms only return a row in the current basis. In
particular the exhaustive search has no random, oracle or transport law. -/
structure Tasks (r : Arms) (H S Z : Program) (U : Cost) (T : ℕ → ℕ)
    (c : Schedule) (b : Budget) (pc : ℕ) (A : Basis m n) (t : Fin m → ℚ)
    (x : Tapes n) (smallWork largeWork F : ℕ) : Prop where
  small : Regime.main c n = false → ∀ s, Input b c A t x s → s.pc = pc+1 →
    Guest.Placed H s.pc (r.tiny s.pc) →
    ∃ z, Local H s z smallWork ∧ z.pc = pc+1+(r.tiny (pc+1)).length ∧
      Output (cvpBits A t).length F (replay A x n).change
        (Reduced.small (replay A x n).basis t) z
  large : Regime.main c n = true → ∀ s, Input b c A t x s → s.pc = largePC r pc →
    Guest.Placed H s.pc (r.large c S Z s.pc) →
    ∃ ν, Stage H s largeWork (Prepared.law (replay A x n).basis t c S Z U T)
      (reached (finish r c S Z pc) (cvpBits A t).length F (replay A x n).change) ν

def cost (r : Arms) (c : Schedule) (S Z : Program) (pc lo hi F : ℕ) :=
  testPrice r pc + (lo + skipPrice r c S Z pc F + hi)

theorem rate {lo hi f : Cost} {ρ : ℝ} (hr : 0 ≤ ρ) (hl : HasRate lo ρ)
    (hh : HasRate hi ρ) (hf : HasRate f 0) :
    HasRate (fun n L => cost r c S Z pc (lo n L) (hi n L) (f n L)) ρ := by
  have skip := ((const_rate (9+LinftySVP.Algorithm.addressBits (finish r c S Z pc))).add hf)
  exact ((const_rate (testPrice r pc)).raise hr).add ((hl.add (skip.raise hr)).add hh)

theorem weaken {P : Program} {α : Type} {b c : ℕ} {μ : PMF (Exit α)}
    {p : PMF α} {post : α → State → Prop} (h : Stage P s b p post μ) (le : b ≤ c) :
    Stage P s c p post μ :=
  ⟨h.segment.weaken le,h.law,fun y hy => ⟨(h.post y hy).1,
    (h.post y hy).2.trans (Nat.add_le_add_left le _)⟩⟩

theorem join {lo hi : ℕ} (tasks : Tasks r H S Z U T c b pc A t x lo hi F)
    (loc : Sites r H c S Z pc) (entry : Input b c A t x s) (atPC : s.pc = pc) :
    ∃ μ, Stage H s (cost r c S Z pc lo hi F)
      (Reduced.law (replay A x n).basis t c S Z U T)
      (reached (finish r c S Z pc) (cvpBits A t).length F (replay A x n).change) μ := by
  obtain ⟨u,start,ready,go⟩ := enter entry loc atPC
  cases test : Regime.main c n with
  | false =>
    rw [test,ite_eq_right (by decide)] at go
    obtain ⟨v,mv,next,out⟩ := tasks.small test u ready go (by rw [go]; exact loc.small)
    obtain ⟨z,done,saved,exit⟩ := skip out loc next
    have atEnd : reached (finish r c S Z pc) (cvpBits A t).length F (replay A x n).change
        (Reduced.small (replay A x n).basis t) z := ⟨exit,saved⟩
    obtain ⟨ν,step⟩ := Stage.point (mv.join done) _ atEnd
    rw [Reduced.law,test,ite_eq_right (by decide)]
    exact (weaken step (Nat.le_add_right _ hi)).before start
  | true =>
    rw [test,ite_eq_left rfl] at go
    obtain ⟨ν,step⟩ := tasks.large test u ready go (by rw [go]; exact loc.big)
    rw [Reduced.law,test,ite_eq_left rfl]
    exact (weaken step (Nat.le_add_left hi (lo + skipPrice r c S Z pc F))).before start

#print axioms join
#print axioms rate
end CVPRelease.SearchFork
