import ExactCVP.ReleaseSplitForest

/-!
# Projection tables use the same two-pass forest with an empty shear

There is a separate array of path words even with no matrix rows. The
bound on the number of roots applies to each tree. Selection happens
only after concatenating all the returned lists, in order.
-/
noncomputable section
namespace CVPRelease.ProjectForest
open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.PairStream
open GDD.Prob (iidList)
open Front (Bits arrivals cap groups groupBits)
open TableRows (standardOrder Tape)
open SplitPaths (routeWords paths routes put)
variable {m B p N : ℕ}

def empty (m : ℕ) : Maps (15*0) m := fun i => Fin.elim0 i

theorem rules (M : Maps (15*0) m) :
    RouteKey.rowRules M (standardOrder m) =
      IntegerTree.rules (Front.key (fun z i => z ((standardOrder m).invFun i)) (standardOrder m) M) := by
  have e : RouteKey.vectorKey M (standardOrder m) =
      (IntegerTree.rules (Front.key (fun z i => z ((standardOrder m).invFun i))
        (standardOrder m) M)).key := by
    funext j x
    simp only [RouteKey.vectorKey,IntegerTree.rules]
    split <;> rfl
  rw [RouteKey.rowRules,e]; rfl

def finish (k w : ℕ) (r : Front.Run 0 m (groups k) m) :=
  Peel.go (empty m) (standardOrder m) (groups k) (cap m 0 w) k (r.2.map RouteLayer.pack)

theorem tape (k w R : ℕ) (sample : Bits B → Vec m) (x : Tape m k w B R) :
    TableRows.raw (standardOrder m) k w R sample x =
      (Front.readHistory (d:=0) (m:=m) k w R (fun _ => sample) x).flatMap (finish k w) := by
  unfold TableRows.raw Front.execute Front.runForest
  apply List.flatMap_congr
  intro r mem
  obtain ⟨seed,rfl⟩ := ForestBound.readList_source (Front.readTrial k w (fun _ => sample)) R x _ mem
  obtain ⟨length,dep⟩ := Peel.trial (d:=0) (m:=m) k w (fun _ => sample) seed
  rw [finish,TableRows.maps_unique (empty m) (Front.readTrial k w (fun _ => sample) seed).1,
    Peel.chronological _ _ _ _ _ dep,rules,Front.runTree,ForestBound.loop_eq_capped,capped_exact,
    List.take_of_length_le length.le]
  rfl

def collect (k w : ℕ) (xs : List (Vec m)) (rs : List ℕ) :=
  Peel.go (empty m) (standardOrder m) (groups k) (cap m 0 w) k (rs.zip xs)

def one (k w : ℕ) (sample : Bits B → Vec m) :=
  let u := arrivals m 0 w
  (iidList ((Poisson.uniform (Bits B)).map sample) u).bind fun xs =>
    (routeWords k u).map (collect k w xs)

set_option maxHeartbeats 800000 in
theorem tree (k w : ℕ) (sample : Bits B → Vec m) :
    (Front.trial (d:=0) (m:=m) (groups k) k w (fun _ => sample)).map (finish k w) =
      one k w sample := by
  rw [Front.trial,PMF.map_bind]
  refine Eq.trans ?_ (PMF.bind_const (Poisson.uniform (Maps (15*0) m)) (one k w sample))
  apply congrArg (PMF.bind _)
  funext M
  rw [Front.batch,Routed.same_iid,SplitPaths.separated,SplitPaths.paired,
    PMF.map_bind,PMF.map_bind,one]
  apply congrArg (PMF.bind _)
  funext xs
  have eq : iidList (Poisson.routed (groups k) (PMF.pure ()) k) (arrivals m 0 w) =
      SplitPaths.routeLaw (groupBits k) k (arrivals m 0 w) :=
    (SplitPaths.routeLaw_eq ..).symm
  erw [eq,SplitPaths.routeLaw,PMF.map_comp,PMF.map_comp,PMF.map_comp,routeWords,PMF.map_comp]
  apply congrArg (fun f => PMF.map f (Poisson.uniform _))
  funext bits
  exact congrArg (Peel.go (empty m) (standardOrder m) (groups k) (cap m 0 w) k)
    (SplitPaths.ordered xs (routes (groupBits k) k (arrivals m 0 w) bits))

theorem raw (k w R : ℕ) (sample : Bits B → Vec m) :
    (Poisson.uniform (Tape m k w B R)).map (TableRows.raw (standardOrder m) k w R sample) =
      (iidList (one k w sample) R).map List.flatten := by
  rw [← tree,SplitPaths.iid_map,← Front.map_readHistory,PMF.map_comp,PMF.map_comp]
  apply congrArg (fun f => PMF.map f (Poisson.uniform _))
  funext bits
  simp only [Function.comp_apply,← List.flatMap_def]
  exact tape k w R sample bits

theorem build (A : Spec.Basis p m) (t : Fin p → ℚ) (q : ℚ) (n k w rep : ℕ)
    (sample : Bits B → Vec m) :
    (Poisson.uniform (Tape m k w B (Cover.repetitions m w rep))).map
      (TableRows.buildAt A t q n k w rep sample) =
      (iidList (one k w sample) (Cover.repetitions m w rep)).map
        (fun xs => TableRows.select (TableRows.score A t) (TableRows.margin n q) xs.flatten) := by
  have eq := congrArg (PMF.map (TableRows.select (TableRows.score A t) (TableRows.margin n q)))
    (raw k w (Cover.repetitions m w rep) sample)
  rw [PMF.map_comp, PMF.map_comp] at eq
  exact eq

#print axioms rules
#print axioms tape
#print axioms tree
#print axioms raw
#print axioms build
end CVPRelease.ProjectForest
