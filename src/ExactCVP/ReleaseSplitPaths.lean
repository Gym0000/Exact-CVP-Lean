import ExactCVP.ReleasePeelFront
import ExactCVP.ReleaseRouteTape

/-!
# Drawing a tree in two passes after its matrix

The marks and path words occupy separate arrays. The matrix may
determine the mark law and must be shared by all the marks of this tree.
Every operation on lists below retains its chronological order.
-/
namespace CVPRelease.SplitPaths
open CVP CVP.PairStream CVP.IntegerAveraging CVP.BinaryFiber
open Front (Bits readList readRecord recordBits)
open GDD.Prob (iidList iidList_zero iidList_succ)

variable {α β γ : Type} {B p k u d m n : ℕ}

def put (v : α) (r : Record n Unit) : Record n α := ⟨r.rootDigit,r.inner,v⟩

def blank : Bits 0 → Unit := fun _ => ()

def routes (p k u : ℕ) :=
  readList (readRecord p blank k) u

def paths (p k u : ℕ) (t : Bits (recordBits 0 p k*u)) :=
  (routes p k u t).map RouteWord.route

theorem bits (p k u B : ℕ) : recordBits 0 p k*u + B*u = recordBits B p k*u := by
  rw [Front.recordBits_eq,Front.recordBits_eq,Nat.zero_add,← Nat.add_mul,Nat.add_comm]

theorem ordered (xs : List (Vec n)) (rs : List (Record (Nat.pow 2 p) Unit)) :
    (List.zipWith put xs rs).map RouteLayer.pack = (rs.map RouteWord.route).zip xs := by
  induction xs generalizing rs with
  | nil => simp
  | cons x xs ih =>
    cases rs with
    | nil => simp
    | cons r rs => rw [List.zipWith_cons_cons,List.map_cons,ih,List.map_cons,List.zip_cons_cons]; rfl

noncomputable section

theorem paired (f : α → β → γ) (μ : PMF α) (ν : PMF β) (u : ℕ) :
    iidList (μ.bind fun x => ν.map (f x)) u =
      (iidList μ u).bind fun xs => (iidList ν u).map (List.zipWith f xs) := by
  induction u with
  | zero => rw [iidList_zero,iidList_zero,iidList_zero,PMF.pure_bind,PMF.pure_map]; rfl
  | succ u ih =>
    rw [iidList_succ,iidList_succ,iidList_succ,PMF.bind_bind,PMF.bind_bind]
    apply congrArg μ.bind
    funext x
    rw [PMF.bind_map,PMF.bind_map]
    simp only [ih,PMF.map_bind,PMF.map_comp,Function.comp_def,List.zipWith_cons_cons]
    exact PMF.bind_comm _ _ _

theorem separated (N : ℕ) [NeZero N] (μ : PMF α) (k : ℕ) :
    Poisson.routed N μ k =
      μ.bind fun x => (Poisson.routed N (PMF.pure ()) k).map (put x) := by
  induction k with
  | zero =>
    simp only [Poisson.routed,Poisson.tagged,PMF.map_bind,PMF.map_comp,
      PMF.pure_map,Function.comp_def]
    exact PMF.bind_comm (Poisson.uniform (Digit N)) μ
      (fun i x => PMF.pure (Poisson.baseRecord (i,x)))
  | succ k ih =>
    rw [Poisson.routed,Poisson.routed,ih]
    simp only [Poisson.tagged,PMF.map_bind,PMF.map_comp,Function.comp_def]
    exact PMF.bind_comm (Poisson.uniform (Digit N)) μ (fun i x =>
      (Poisson.routed N (PMF.pure ()) k).map fun r => Poisson.attach (i,put x r))

def routeLaw (p k u : ℕ) :=
  (Poisson.uniform (Bits (recordBits 0 p k*u))).map (routes p k u)

theorem routeLaw_eq (p k u : ℕ) :
    routeLaw p k u = iidList (Poisson.routed (2^p) (PMF.pure ()) k) u := by
  rw [routeLaw,routes,Front.map_readList,Front.map_readRecord]
  have eq : (Poisson.uniform (Bits 0)).map blank = PMF.pure () := PMF.map_const ..
  rw [eq]

theorem record_law (f : Bits B → α) (p k u : ℕ) :
    (Poisson.uniform (Bits (recordBits B p k*u))).map (readList (readRecord p f k) u) =
    (iidList ((Poisson.uniform (Bits B)).map f) u).bind fun xs =>
      (routeLaw p k u).map (List.zipWith put xs) := by
  rw [Front.map_readList,Front.map_readRecord,separated,paired,routeLaw_eq]

theorem packed (f : Bits B → Vec n) (p k u : ℕ) :
    (Poisson.uniform (Bits (recordBits B p k*u))).map
      (fun bits => (readList (readRecord p f k) u bits).map RouteLayer.pack) =
    (iidList ((Poisson.uniform (Bits B)).map f) u).bind fun xs =>
      (Poisson.uniform (Bits (recordBits 0 p k*u))).map (fun t => (paths p k u t).zip xs) := by
  rw [show (fun bits => (readList (readRecord p f k) u bits).map RouteLayer.pack) =
    List.map RouteLayer.pack ∘ readList (readRecord p f k) u from rfl,
    ← PMF.map_comp,record_law,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext xs
  simp only [routeLaw,PMF.map_comp,Function.comp_def,ordered,paths]

theorem trial (k w : ℕ) (sample : Front.Sampler d m n B) :
    let u := Front.arrivals n d w
    let p := Front.groupBits k
    (Poisson.uniform (Bits (Front.treeBits d m n k w B))).map (Front.readTrial k w sample) =
      (Poisson.uniform (Maps (15*d) m)).bind fun M =>
        (iidList ((Poisson.uniform (Bits B)).map (sample M)) u).bind fun xs =>
          (routeLaw p k u).map (fun rs => (M,List.zipWith put xs rs)) := by
  intro u p
  rw [Front.map_readTrial,Front.trial]
  apply congrArg (PMF.bind _)
  funext M
  rw [Front.batch,Routed.same_iid,separated,paired,PMF.map_bind]
  simp only [routeLaw_eq,PMF.map_comp,Function.comp_def]
  rfl

end

#print axioms paths
#print axioms bits
#print axioms paired
#print axioms separated
#print axioms ordered
#print axioms record_law
#print axioms packed
#print axioms trial
end CVPRelease.SplitPaths
