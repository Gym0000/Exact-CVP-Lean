import ExactCVP.ReleaseSplitPaths
import ExactCVP.ReleaseForest
import ExactCVP.ReleasePeelRAM

/-!
# A matrix draw, two independent batches, and the paid peel of each tree

This is a distributional identity at a fixed shared child table. The
per-tree result is the same list seen by the physical peel. Neither
the matrix nor the marks can be reused for a different tree.
-/
noncomputable section
namespace CVPRelease.SplitPaths
open CVP CVP.PairStream CVP.IntegerAveraging CVP.BinaryFiber
open Front (Bits readList readRecord recordBits arrivals cap groups groupBits)
open GDD.Prob (iidList iidList_zero iidList_succ)

variable {α β : Type} {B p k u d m n : ℕ}

theorem iid_map (μ : PMF α) (f : α → β) (t : ℕ) :
    iidList (μ.map f) t = (iidList μ t).map (List.map f) := by
  induction t with
  | zero => rw [iidList_zero,iidList_zero,PMF.pure_map]; rfl
  | succ t ih =>
    rw [iidList_succ,iidList_succ,PMF.bind_map,PMF.map_bind,ih]
    simp only [PMF.map_comp,Function.comp_def,List.map_cons]

def routeWords (k u : ℕ) :=
  (Poisson.uniform (Bits (recordBits 0 (groupBits k) k*u))).map (paths (groupBits k) k u)

def collect (M : Maps (15*d) m) (k quota : ℕ) (xs : List (Vec (15*d+m))) (rs : List ℕ) :=
  Peel.go M (Shear.order d m) (groups k) quota k (rs.zip xs)

def tree (k a w : ℕ) (sample : Front.Sampler d m (15*d+m) B) :=
  let u := arrivals (15*d+m) d w
  (Poisson.uniform (Maps (15*d) m)).bind fun M =>
    (iidList ((Poisson.uniform (Bits B)).map (sample M)) u).bind fun xs =>
      (routeWords k u).map (collect M k (cap a d w) xs)

def finish (k a w : ℕ) (r : Front.Run d m (groups k) (15*d+m)) :=
  Peel.go r.1 (Shear.order d m) (groups k) (cap a d w) k (r.2.map RouteLayer.pack)

set_option maxHeartbeats 800000 in
theorem single (k a w : ℕ) (sample : Front.Sampler d m (15*d+m) B) :
    (Front.trial (groups k) k w sample).map (finish k a w) = tree k a w sample := by
  rw [← Front.map_readTrial,trial]
  erw [PMF.map_bind,tree]
  apply congrArg (PMF.bind _)
  funext M
  erw [PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext xs
  erw [PMF.map_comp,routeLaw,PMF.map_comp,routeWords,PMF.map_comp]
  apply congrArg (fun f => PMF.map f (Poisson.uniform _))
  funext tape
  exact congrArg (Peel.go M (Shear.order d m) (groups k) (cap a d w) k)
    (ordered xs (routes (groupBits k) k (arrivals (15*d+m) d w) tape))

theorem forest (k a w R : ℕ) (sample : Front.Sampler d m (15*d+m) B) :
    (Poisson.uniform (Bits (Front.totalBits d m (15*d+m) k w B R))).map
        (Front.execute Shear.splitCoeffs Shear.splitIndex k a w R sample) =
      (iidList (tree k a w sample) R).map List.flatten := by
  rw [← single,iid_map,← Front.map_readHistory,PMF.map_comp,PMF.map_comp]
  apply congrArg (fun f => PMF.map f (Poisson.uniform _))
  funext bits
  simp only [Function.comp_apply,← List.flatMap_def]
  exact (Peel.tape k a w R sample bits).symm

theorem after_table (A : Spec.Basis n (15*d+m)) (t : Fin n → ℚ) (q : ℚ)
    (r a R : ℕ) (xs : List (Vec (15*d+m-(Projector.step A q r).cut.val))) :
    let j := Forest.depth A q r
    let h := (Projector.step A q r).cut
    let s := SeriesRows.prepare A (Nat.le_of_lt_succ h.isLt) t q r
      (Projector.step A q r).index (j+1) xs
    Forest.forest A t q RecPlan.fair r a R xs =
      (iidList (tree j a (Regime.pad r) s.read) R).map List.flatten := by
  intro j h s
  rw [Forest.forest,PMF.monad_map_eq_map,RecPlan.fair]
  exact forest j a (Regime.pad r) R s.read

/-- The actual chronological collection is also the value observed in
the final memory of a successful placement. No ideal pairing primitive. -/
theorem observed (s : LayerInit.Source) (B : ℕ) (hN : s.N = groups s.j)
    {xs : List (Vec (15*s.d+s.m))} {rs : List ℕ} (eq : PeelRAM.rows s = rs.zip xs)
    {v : LinftySVP.Algorithm.Memory} (out : PeelRAM.Output s B v) :
    PeelRAM.readback (15*s.d+s.m) v = collect s.M s.j B xs rs := by
  rw [out.readback_eq,PeelRAM.answer,hN,eq]; rfl

#print axioms single
#print axioms forest
#print axioms after_table
#print axioms observed
end CVPRelease.SplitPaths
