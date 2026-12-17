import ExactCVP.ReleaseImageSource

/-! # Direct request from the actual turn stack -/
namespace CVPRelease.ReleaseImage
open LinftySVP.Algorithm (Program State Memory)
open CVP.Parameters (Schedule Fits cold labels)
open Spec (Basis Coeff)
open RoundImage (Core Body)
open RoundStart (core)
open Greedy (Tapes)
open TrialStock (atReg)
open ListHeaders (Args View)
open GridRAM (PairAt)

variable {m n F w G pc inc : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {c : Schedule} {z s : State} {P Z : Program}
    {T : ℕ → ℕ} {growth : TrialFold.Fees} {body : Body} {ρ δ : ℝ}

def coldArgs (c : Schedule) (n F : ℕ) (u : Memory) (q : Grid.Width) : Args :=
  ⟨F+38,atReg u 239,atReg u 224,atReg u 127,cold c n,n-labels c n,
    q.1,q.2,0,1,atReg u 221,atReg u 227⟩

def coldView (B : Basis m n) (t : Fin m → ℚ) (u : Memory) : View :=
  ⟨atReg u 221,atReg u 222,atReg u 226,Twice.inputDen B t⟩

namespace Source
variable (h : Source c A t x us z)
include h

theorem coldData (e : RoundStack.Start P (core c A t x z Z T w G growth) body pc F inc s)
    (q : Grid.Width) :
    let a := coldArgs c n F z.mem q
    let d := coldView (current A x) t z.mem
    ListHeaders.Resident a d (current A x) t t s.mem ∧ ListInvoke.Layout a d (current A x) := by
  intro a d
  obtain ⟨wire,_,sc⟩ := h.old e
  have le : atReg z.mem 212 ≤ F := e.floor
  obtain ⟨hp,he,mx,tg,_,rows,g,cg,k,ck⟩ := h.tower
  have layout := h.stock.layout
  have mat : s.mem 221 = z.mem 221 := e.fixed _ (by unfold RoundImage.fixed;decide)
  have rhs : s.mem 222 = z.mem 222 := e.fixed _ (by unfold RoundImage.fixed;decide)
  have score := sc.xs
  have tgt := sc.vs
  rw [mat] at score
  rw [rhs] at tgt
  have packed : GramRAM.Packed s.mem (atReg z.mem 226)
      (GramScale.columns (current A x) t) (GramScale.rhs (current A x) t) := by
    intro i hi r
    have := Nat.mul_le_mul_right m hi
    rw [Nat.succ_mul] at cg
    exact (e.high (atReg z.mem 226 + i*m + r.val) (by omega)
      (by change _ < atReg z.mem 212;omega)).trans (h.ready.cache.2.2.1.packed i hi r)
  have cached : CacheRAM.Materialized (atReg z.mem 227)
      (LevelReuse.prepare (current A x) t) z.mem := by
    rw [TrialStock.atReg_eq h.ready.cache.1]
    exact h.ready.cache.2.2.1.cache
  have fields : (Spec.basisFields (current A x)).length ≤ CVPRelease.Input.fieldCount m n := by
    rw [← CVPRelease.Input.fields_length (current A x) t,CVPRelease.Input.fields,List.length_append]
    exact Nat.le_add_right ..
  have e1 := layout.matrix.1
  have e2 := layout.target.1
  have e3 := layout.moves.1
  refine ⟨⟨?_,?_,?_,?_,?_,wire,Twice.inputDen_eq ..,score,tgt,packed,
    SpineRAM.cache_keep cached (fun i lo hi => e.high _ (k.trans lo) (hi.trans_le ck))⟩,
    ?_,?_,?_,g,k,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [a,d,coldArgs,coldView];omega

theorem directStart (fit : Fits c ρ δ)
    (e : RoundStack.Start P (core c A t x z Z T w G growth) body pc F inc s)
    {q : Grid.Width} (mem : q ∈ TrialTable.coldPairs (current A x) c)
    (pair : PairAt s.mem 152 q) (margin : PairAt s.mem 154 (0,1)) :
    ListInvoke.Start .direct (coldArgs c n F z.mem q) (coldView (current A x) t z.mem)
      (current A x) t t s := by
  obtain ⟨data,layout⟩ := h.coldData e q
  have positive := GridFilter.grid_positive (current A x) q (List.mem_filter.mp mem).1
  have full := h.stock
  have cnt := full.moves.counters
  have signed : z.mem 127 = (atReg z.mem 127:ℤ) := by
    rw [TrialStock.atReg_eq cnt.shorter];exact cnt.shorter
  have wide : 15 * cold c n ≤ n := by
    have := ((Regime.runs_iff.mp full.main).large fit).width
    obtain ⟨h₁,h₂⟩ := ((Regime.runs_iff.mp full.main).large fit).nested
    omega
  have word (i : ℕ) (hi : RoundImage.fixed i) : s.mem i = z.mem i := e.fixed _ hi
  have base (i : ℕ) (hi : TrialStock.Base i) (f : RoundImage.fixed i) :
      s.mem i = (atReg z.mem i:ℤ) := (word i f).trans (full.base_signed i hi)
  refine ⟨⟨?_,?_,e.entry.high⟩,data,⟨positive.1,positive.2,by change (0:ℤ) < 1;decide,fun _ => ⟨rfl,rfl⟩⟩,
    layout,h.independent,h.positive,wide,e.entry.clean,e.live⟩
  · refine ⟨e.entry.cursor,?_,?_,?_,?_,?_,?_,?_,pair.1,pair.2,margin.1,margin.2,?_,?_⟩
    · exact (word 241 (by unfold RoundImage.fixed;decide)).trans full.canonical.rows
    · exact (word 240 (by unfold RoundImage.fixed;decide)).trans full.canonical.rank
    · exact base 239 (by unfold TrialStock.Base;decide) (by unfold RoundImage.fixed;decide)
    · exact base 224 (by unfold TrialStock.Base;decide) (by unfold RoundImage.fixed;decide)
    · exact (word 127 (by unfold RoundImage.fixed;decide)).trans signed
    · exact (word 121 (by unfold RoundImage.fixed;decide)).trans cnt.lower
    · exact (word 124 (by unfold RoundImage.fixed;decide)).trans cnt.coldTable
    · exact (word 227 (by unfold RoundImage.fixed;decide)).trans h.addr
    · exact base 221 (by unfold TrialStock.Base;decide) (by unfold RoundImage.fixed;decide)
  · exact ⟨rfl,base 222 (by unfold TrialStock.Base;decide) (by unfold RoundImage.fixed;decide),
      (word 226 (by unfold RoundImage.fixed;decide)).trans h.cols,
      (word 220 (by unfold RoundImage.fixed;decide)).trans full.canonical.scale⟩

theorem directLaw (e : RoundStack.Start P (core c A t x z Z T w G growth) body pc F inc s)
    (q : Grid.Width) :
    let D := ListInvoke.request (coldArgs c n F z.mem q) (coldView (current A x) t z.mem)
      (current A x) t s.mem
    (ListSpine.issued D).map (CleanList.choose (current A x) t) =
      RoundImage.directLaw (core c A t x z Z T w G growth) q := by
  intro D
  have count := h.stock.moves.counters
  have bound := h.tower.2.2.2.2.2.1
  have eq : D.us = GridArgs.coldRows n z.mem := e.moves h.stock.moves.high bound
  rw [ListSpine.issued,eq,ListSpine.variance_eq]
  change _ = GridArgs.directCall (current A x) t RecPlan.fair z.mem (GridSolve.decode q)
  rw [GridArgs.directCall,count.lower,count.coldTable,count.forest,Int.toNat_natCast,
    Int.toNat_natCast,Int.toNat_natCast,GridSolve.decode_eq,PMF.monad_map_eq_map]
  simp only [D,ListInvoke.request,coldArgs,Int.cast_zero,Int.cast_one,zero_div,
    RationalChart.Exact.zero_eq]

end Source
#print axioms Source.coldData
#print axioms Source.directStart
#print axioms Source.directLaw
end CVPRelease.ReleaseImage
