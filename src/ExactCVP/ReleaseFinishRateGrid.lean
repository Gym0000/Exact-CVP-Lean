import ExactCVP.ReleaseFinishRatePlaced
import ExactCVP.ReleaseCorrectLength

/-!
# Widths of calls issued from the original grid

The wire allowance is evaluated at the original CVP length. The retained
position controls the raw-root theorem and the cap. The move count uses
the requested prefix depth even for a list generated at the hot depth.
-/
namespace CVPRelease.FinishRate

open Spec (Basis Coeff)
open CVP.Parameters (Schedule Cost cold hot labels table padding)
open LinftySVP.Algorithm (Program)
open InputBounds (W Target BeforeTables Movement)
open ForestInput (moving prefixOf raw)
open CorrSpace (Plan)

variable {m n L i a d : ℕ} {sch : Schedule} {B A : Basis m n} {t y : Fin m → ℚ}
  {st : CVPBase.LLLState m n} {S : Program} {U : Cost} {us xs : List (Coeff n)}
  {r margin : ℚ} {c : Call}

/-- Polynomial allowances for the two quantities not already bounded by W. -/
def rootLimit (n L : ℕ) := 72 * Nat.pow (L+n+W L+1) 11

def capLimit (n L : ℕ) := 3 + n + W L + 2*(1+L*(1+(1+n*W L))) + 1

def payloadBits (n L pcBits : ℕ) := L + n + W L + rootLimit n L + pcBits

/-- All input data except the placement. In particular this records
separate R, K and cap bounds, before evaluating any postprocessor. -/
structure GridBounds (c : Call) (L : ℕ) : Prop where
  rows : c.m ≤ L
  wire : (Spec.cvpBits c.A c.t).length ≤ W L
  a : c.a ≤ c.n
  d : c.d ≤ c.n
  b : c.b.natAbs.size ≤ W L
  q : c.q.natAbs.size ≤ W L
  roots : rowWidth c.raw ≤ rootLimit c.n L
  moves : rowWidth c.us ≤ W L
  R : c.R ≤ ForestInput.count c.n 4 * 2^(c.a+19*c.d+4*padding c.n)
  K : c.K ≤ W L * 2^(132*c.d)
  cap : c.p.cap ≤ capLimit c.n L

theorem GridBounds.payload (h : GridBounds c L) {P : ℕ} (pc : c.pc.size ≤ P) :
    Payload c (payloadBits c.n L P) := by
  have ha := (size_self c.a).trans h.a
  have hd := (size_self c.d).trans h.d
  have := h.rows
  have := h.wire
  have := h.b
  have := h.q
  have := h.roots
  have := h.moves
  unfold payloadBits
  constructor <;> omega

theorem transmitted (h : Movement A L)
    (hu : us ∈ (moving A RecPlan.fair (NetCall.service S U) sch 4).support) (d : ℕ) :
    (prefixOf A d 4 us).length ≤ W L * 2^(132*d) ∧ rowWidth (prefixOf A d 4 us) ≤ W L := by
  refine ⟨?_,rowWidth_le.mpr fun x hx => ((h.moving sch hu).2 x
    (List.mem_cons_of_mem _ (List.mem_of_mem_take hx))).1⟩
  rw [prefixOf, List.length_take]
  exact (min_le_left ..).trans (h.repetitions d)

/-- Fields of one call to ListProgram.given with confidence four. -/
def request (p : Plan) (A : Basis m n) (y : Fin m → ℚ) (us xs : List (Coeff n))
    (r margin : ℚ) (a d pc : ℕ) : Call :=
  ⟨m,n,{ p with cap := CleanList.cap A d r },A,y,prefixOf A d 4 us,xs,
    a,d,margin.num,margin.den,pc⟩

theorem request_margin (p : Plan) (A : Basis m n) (y : Fin m → ℚ) (us xs : List (Coeff n))
    (r margin : ℚ) (a d pc : ℕ) :
    CleanSetup.margin (request p A y us xs r margin a d pc).desc = margin := by
  change (margin.num : ℚ) / (margin.den : ℤ) = margin
  rw [Int.cast_natCast, Rat.num_div_den]

/-- Every supported realization, including repeated raw rows and arbitrary
decoder replies. No success, short-vector or independence-of-draws event
is an extra premise. -/
theorem issued (ok : Regime.Valid sch n) (h : BeforeTables B t st L i)
    (target : Target st.basis y L) (pos : r ∈ GridSolve.positions st.basis d)
    (hm : Spine.Fits (W L) margin) (ha : a ≤ n)
    (hu : us ∈ (moving st.basis RecPlan.fair (NetCall.service S U) sch 4).support)
    (hx : xs ∈ (raw st.basis y r RecPlan.fair d a 4).support) (p : Plan) (pc : ℕ) :
    GridBounds (request p st.basis y us xs r margin a d pc) L := by
  have hr := (h.grid.position pos).1.fits
  have hd : d ≤ n := by have := GridSolve.saved _ pos; omega
  have rows := h.original.rows
  obtain ⟨u,len,fields⟩ := TotalWidth.raw_bounds ok h.state.stage.represents.independent
    h.state.basis target.fields pos hr hx
  obtain ⟨moves,width⟩ := transmitted h.movement hu d
  refine ⟨rows,target.length,ha,hd,hm.size.1,hm.size.2,?_,width,len,moves,?_⟩
  · change rowWidth xs ≤ rootLimit n L
    rw [rowWidth_le, rootLimit, Nat.pow_eq]
    intro x hmem j
    exact ((fields x hmem j).1.trans u).trans (Nat.mul_le_mul_left 72
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right rows n) (W L)) 1) 11))
  · change CleanList.cap st.basis d r ≤ capLimit n L
    refine (CorrectLength.cap_le st.basis h.state.basis hr d).trans ?_
    unfold CorrectLength.fuel capLimit
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right
      (Nat.add_le_add_left ((size_self d).trans hd) 3) _)
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ rows) _))) _

theorem direct (ok : Regime.Valid sch n) (h : BeforeTables B t st L i)
    (pos : r ∈ GridSolve.positions st.basis (cold sch n))
    (hu : us ∈ (moving st.basis RecPlan.fair (NetCall.service S U) sch 4).support)
    (hx : xs ∈ (raw st.basis t r RecPlan.fair (cold sch n) (n-labels sch n) 4).support)
    (p : Plan) (pc : ℕ) :
    GridBounds (request p st.basis t us xs r 0 (n-labels sch n) (cold sch n) pc) L :=
  issued ok h h.targets.direct pos
    ((show Spine.Fits 1 0 by unfold Spine.Fits; decide).mono (InputBounds.W_pos L)) (Nat.sub_le ..) hu hx p pc

/-- Either actual tagged target. The tolerance comes from the cold
position and the variance and move prefix from the hot position. -/
theorem warm (ok : Regime.Valid sch n) (h : BeforeTables B t st L i)
    (w : Fin n → Bool) (side : y = (ActualTags.queries st.basis t w).1 ∨
      y = (ActualTags.queries st.basis t w).2)
    {coldSq : ℚ} (first : coldSq ∈ GridSolve.positions st.basis (cold sch n))
    (pos : r ∈ GridSolve.positions st.basis (hot sch n))
    (hu : us ∈ (moving st.basis RecPlan.fair (NetCall.service S U) sch 4).support)
    (hx : xs ∈ (raw st.basis y r RecPlan.fair (hot sch n) (table n) 4).support)
    (p : Plan) (pc : ℕ) :
    GridBounds (request p st.basis y us xs r (ActualTags.tolerance sch n coldSq)
      (table n) (hot sch n) pc) L := by
  have ht : Target st.basis y L := by
    rcases side with rfl | rfl
    · exact (h.targets.warm w).1
    · exact (h.targets.warm w).2
  exact issued ok h ht pos ((h.grid.position first).1.tolerance sch).2
    (by unfold table; omega) hu hx p pc

#print axioms request
#print axioms rootLimit
#print axioms capLimit
#print axioms payloadBits
#print axioms request_margin
#print axioms GridBounds.payload
#print axioms transmitted
#print axioms issued
#print axioms direct
#print axioms warm

end CVPRelease.FinishRate
