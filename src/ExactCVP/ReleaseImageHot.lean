import ExactCVP.ReleaseImageDirect

/-! # Read the hot width and the actual unreduced margin at the paired entry -/
namespace CVPRelease.ReleaseImage
open LinftySVP.Algorithm (Program State Memory)
open CVP.Parameters (Schedule Fits hot labels table)
open Spec (Basis Coeff)
open RoundImage (Core Body)
open RoundStart (core)
open Greedy (Tapes)
open TrialStock (atReg)
open GridRAM (PairAt)

variable {m n F w G pc inc : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {c : Schedule} {z s : State} {P Z : Program}
    {T : ℕ → ℕ} {growth : TrialFold.Fees} {body : Body} {ρ δ : ℝ}

def hotArgs (c : Schedule) (n N F : ℕ) (u q : Grid.Width) : ListHeaders.Call :=
  ⟨F+38,N,hot c n,table n,q.1,q.2,((labels c n*u.1:ℕ):ℤ),(u.2:ℤ)⟩

namespace Source
variable (h : Source c A t x us z)
include h

theorem hotStart (fit : Fits c ρ δ)
    (e : RoundStack.Start P (core c A t x z Z T w G growth) body pc F inc s)
    {u q : Grid.Width} (left : u ∈ TrialTable.coldPairs (current A x) c)
    (right : q ∈ TrialTable.hotPairs (current A x) c)
    (pair : PairAt s.mem 152 q) (margin : PairAt s.mem 154 (labels c n*u.1,u.2)) :
    HotPair.Begin (current A x) t (atReg z.mem 239) us (hotArgs c n us.length F u q) s := by
  obtain ⟨wire,rows,sc⟩ := h.old e
  have qp := GridFilter.grid_positive (current A x) q (List.mem_filter.mp right).1
  have up := GridFilter.grid_positive (current A x) u (List.mem_filter.mp left).1
  have data := h.stock
  have cnt := data.moves.counters
  have wide : 15 * hot c n ≤ n := by
    have := ((Regime.runs_iff.mp data.main).large fit).width
    omega
  have old : atReg z.mem 212 ≤ F := e.floor
  have size := h.tower.2.1
  unfold CVPRelease.Input.fieldCount at size
  have inside : atReg z.mem 239+2*m*(n+1) ≤ F+38 := by
    have eq : 2*m*(n+1) = 2*(m*n)+2*m := by ring
    omega
  have word (i : ℕ) (hi : RoundImage.fixed i) : s.mem i = z.mem i := e.fixed _ hi
  exact ⟨⟨⟨(word 239 (by unfold RoundImage.fixed;decide)).trans
      (data.base_signed _ (by unfold TrialStock.Base;decide)),
    (word 240 (by unfold RoundImage.fixed;decide)).trans data.canonical.rank,
    (word 241 (by unfold RoundImage.fixed;decide)).trans data.canonical.rows,e.entry.cursor⟩,
    h.tower.1,inside,wire,e.entry.clean⟩,rows,
    ⟨e.entry.cursor,rows.count,(word 120 (by unfold RoundImage.fixed;decide)).trans cnt.upper,
     (word 123 (by unfold RoundImage.fixed;decide)).trans cnt.hotTable,pair.1,pair.2,
     margin.1,margin.2,⟨qp.1,qp.2,Int.natCast_pos.mpr up.2⟩,e.entry.clean⟩,sc,h.positive,
    h.independent,wide,rfl,(word 126 (by unfold RoundImage.fixed;decide)).trans cnt.forest,e.live⟩

theorem hotLaw (e : RoundStack.Start P (core c A t x z Z T w G growth) body pc F inc s)
    (u q : Grid.Width) :
    HotPair.runLaw (current A x) t s c Z T (hotArgs c n us.length F u q) =
      RoundImage.pairLaw (core c A t x z Z T w G growth) u q := by
  have le : atReg z.mem 224 + atReg z.mem 105*n ≤ atReg z.mem 212 := by
    rw [TrialStock.atReg_eq h.stock.moves.full];exact h.tower.2.2.2.2.1
  have tags : s.mem 122 = (labels c n:ℤ) :=
    (e.fixed _ (by unfold RoundImage.fixed;decide)).trans h.stock.moves.counters.tags
  refine Eq.trans ?_ (e.pairLaw u q h.stock.moves.high le)
  have eq : GridArgs.margin s.mem (GridSolve.decode u) =
      (((labels c n*u.1:ℕ):ℤ):ℚ) / ((u.2:ℤ):ℚ) := by
    rw [GridArgs.margin,RationalChart.Exact.mul_eq,RationalChart.Exact.integer_eq,
      tags,GridSolve.decode_eq]
    push_cast
    rw [mul_div_assoc]
  rw [eq,GridSolve.decode_eq]
  rfl

end Source

#print axioms hotArgs
#print axioms Source.hotStart
#print axioms Source.hotLaw
end CVPRelease.ReleaseImage
