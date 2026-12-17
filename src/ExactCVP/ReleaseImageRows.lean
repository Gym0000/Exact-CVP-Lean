import ExactCVP.ReleaseImageLocal
import ExactCVP.ReleaseHotWords

/-! # Bound both actual hot table outputs using the original public input -/
namespace CVPRelease.ReleaseImage
open LinftySVP.Algorithm (Program State)
open CVP.Parameters (Schedule Cost cold hot table labels)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open TapeRAM (Tape)
open ListHeaders (Side)

variable {m n F : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {c : Schedule} {z : State} {S : Program} {U : Cost}
    {u q : Grid.Width}

theorem member {B : Basis m n} {d : ℕ} (mem : q ∈ GridSwitch.listAt B d) :
    GridSolve.decode q ∈ GridSolve.positions B d := by
  have h : GridSolve.decode q ∈ (GridSwitch.listAt B d).map GridSolve.decode :=
    List.mem_map.mpr ⟨q,mem,rfl⟩
  unfold GridSwitch.listAt at h
  rw [GridFilter.ordered] at h
  exact h

theorem hot_margin (c : Schedule) (n : ℕ) (u : Grid.Width) :
    (((labels c n*u.1:ℕ):ℤ):ℚ) / ((u.2:ℤ):ℚ) =
      ActualTags.tolerance c n (GridSolve.decode u) := by
  rw [ActualTags.tolerance_eq,GridSolve.decode_eq]
  push_cast
  rw [mul_div_assoc]

theorem make (side : Side) (B : Basis m n) (t : Fin m → ℚ) (w : Tape n)
    (c : Schedule) (us : List (Coeff n)) (u q : Grid.Width) (F : ℕ)
    (whole : ForestInput.prefixOf B (hot c n) 4 us = us) :
    HotPair.law side B t w (hotArgs c n us.length F u q) us =
      Warm.make B (GridSolve.decode u) (GridSolve.decode q) us RecPlan.fair c
        (side.query B t w) := by
  unfold HotPair.law
  simp only [hotArgs]
  rw [hot_margin,← GridSolve.decode_eq, Warm.make, ListProgram.given]
  simp only [ListProgram.finish,whole]
  rfl

structure History (A : Basis m n) (t : Fin m → ℚ) (S : Program) (U : Cost)
    (x : Tapes n) (us : List (Coeff n)) (c : Schedule) : Prop where
  full : LinearIndependent ℚ A.col
  valid : Regime.Valid c n
  pre : x ∈ (Greedy.history A (Driver.rounds n) S U n).support
  moves : us ∈ (ForestInput.moving (replay A x n).basis RecPlan.fair (NetCall.service S U) c 4).support

theorem bounded_make {L : ℕ} {st : CVPBase.LLLState m n}
    (facts : InputBounds.Bounds A t S U st L) (valid : Regime.Valid c n)
    (moves : us ∈ (ForestInput.moving st.basis RecPlan.fair (NetCall.service S U) c 4).support)
    (u v : ℚ) (y : Fin m → ℚ)
    (pos : v ∈ GridSolve.positions st.basis (hot c n))
    (target : InputBounds.Target st.basis y L) :
    ∀ ys ∈ (Warm.make st.basis u v us RecPlan.fair c y).support,
      HotPair.Small (OrientRate.dataWidth n L) (JoinEnvelope.warmSize c n L) ys := by
  intro ys mem
  have le := JoinEnvelope.warm_coefficients facts valid moves pos target mem
  have size : ResultBits.base L ≤ OrientRate.dataWidth n L :=
    Nat.le_add_left (ResultBits.base L) (L + InputBounds.W L)
  exact ⟨(OrientRate.listBits_le le).trans size,JoinEnvelope.warm_length mem L⟩

namespace History
variable (h : History A t S U x us c)
include h

theorem facts : InputBounds.Bounds A t S U (replay A x n) (cvpBits A t).length := by
  apply InputBounds.of_support h.full
  rw [Greedy.law_eq_map]
  exact (PMF.mem_support_map_iff ..).mpr ⟨x,h.pre,rfl⟩

theorem price_rows (u v : ℚ) (y : Fin m → ℚ)
    (pos : v ∈ GridSolve.positions (replay A x n).basis (hot c n))
    (target : InputBounds.Target (replay A x n).basis y (cvpBits A t).length) :
    let L := (cvpBits A t).length
    ∀ ys ∈ (Warm.make (replay A x n).basis u v us RecPlan.fair c y).support,
      HotPair.Small (OrientRate.dataWidth n L) (JoinEnvelope.warmSize c n L) ys := by
  exact bounded_make (st:=replay A x n) h.facts h.valid h.moves u v y pos target

theorem rows (src : Source c A t x us z) (right : q ∈ TrialTable.hotPairs (replay A x n).basis c)
    (u : Grid.Width) (F : ℕ) (w : Tape n) (side : Side) :
    let L := (cvpBits A t).length
    ∀ ys ∈ (HotPair.law side (replay A x n).basis t w (hotArgs c n us.length F u q) us).support,
      HotPair.Small (OrientRate.dataWidth n L) (JoinEnvelope.warmSize c n L) ys := by
  intro L
  have sample := src.stock.moves.samples
  have whole := (sample.both src.stock.moves.counters).1.symm.trans sample.whole
  rw [make _ _ _ _ _ _ _ _ _ whole]
  have target : InputBounds.Target (replay A x n).basis (side.query (replay A x n).basis t w) L := by
    cases side
    · exact (h.facts.targets.warm w).1
    · exact (h.facts.targets.warm w).2
  exact h.price_rows _ _ _ (member right) target

theorem scale :
    let L := (cvpBits A t).length
    m ≤ OrientRate.dataWidth n L ∧ (cvpBits (replay A x n).basis t).length ≤ OrientRate.dataWidth n L := by
  intro L
  have dim : m ≤ L := h.facts.original.rows
  have wire : (cvpBits (replay A x n).basis t).length ≤ InputBounds.W L := h.facts.targets.direct.length
  unfold OrientRate.dataWidth
  omega

end History
#print axioms member
#print axioms make
#print axioms bounded_make
#print axioms History.price_rows
#print axioms History.facts
#print axioms History.rows
#print axioms History.scale
end CVPRelease.ReleaseImage
