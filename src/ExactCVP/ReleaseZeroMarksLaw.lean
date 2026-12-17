import ExactCVP.ReleaseZeroMarksGate

/-! # Exact mark and route distributions

The empty source is total at every matrix and every rational parameter.
Its zero-width sampler still contributes one occurrence per arrival.
-/

namespace CVPRelease.ZeroMarks

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LeafBatch (Row Header)
open CVPRelease.Flow (Segment Exit)
open CVP.BinaryFiber
open Guest (Clean)


open CVP.PairStream (Record)
open Front (Bits recordBits readList readRecord)
open GDD.Prob (iidList iidList_succ)

variable {α : Type} {n u p k B d r D c : ℕ}

noncomputable def marks (f : Bits B → Row n) (u : ℕ) :=
  iidList ((CVP.Poisson.uniform (Bits B)).map f) u

theorem tape_uniform (b : ℕ) : TapeRAM.tapeLaw b = CVP.Poisson.uniform (Bits b) := rfl

theorem repeated (law : PMF α) (u : ℕ) :
    (List.replicate u ()).mapM (fun _ => law) = iidList law u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [List.replicate_succ,List.mapM_cons,iidList_succ,← ih]
    rfl

theorem producer_law (q : EndLeaf.Request d r D c) (u : ℕ) :
    LeafBatch.joint q u = marks (q.reader.read q.M) u := repeated _ u

theorem zeros_law (n u : ℕ) :
    marks (fun _ : Bits 0 => (0 : Row n)) u = PMF.pure (zeros n u) := by
  have pure : (CVP.Poisson.uniform (Bits 0)).map (fun _ => (0 : Row n)) = PMF.pure 0 :=
    PMF.map_const ..
  rw [marks,pure]
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [iidList_succ,PMF.pure_bind,ih,PMF.pure_map,zeros,zeros,List.replicate_succ]

/-- All mathematical fields are allowed to be degenerate. The RAM
requires no resident encoding of these fields for an empty child. -/
structure Source (d r D c : ℕ) where
  A : Spec.Basis D (15*d+r)
  hk : c ≤ 15*d+r
  t : Fin D → ℚ
  Q : ℚ
  orig : ℕ
  level : ℕ
  depth : ℕ
  xs : List (Row (15*d+r-c))
  M : Maps (15*d) r

namespace Source

variable (q : Source d r D c)

def reader := SeriesRows.prepare q.A q.hk q.t q.Q q.orig q.level q.depth q.xs
def sample := q.reader.read q.M
def N := q.xs.length

def request (pos : 0 < q.N) : EndLeaf.Request d r D c :=
  ⟨q.A,q.hk,q.t,q.Q,q.orig,q.level,q.depth,q.xs,pos,q.M⟩

theorem empty (h : q.N = 0) : q.reader.count = 0 ∧ ∀ t, q.sample t = 0 := by
  have e := List.length_eq_zero_iff.mp h
  unfold sample reader
  rw [e]
  exact ⟨rfl,fun _ => rfl⟩

theorem law (h : q.N = 0) (u : ℕ) : marks q.sample u = PMF.pure (zeros (15*d+r) u) := by
  have e := List.length_eq_zero_iff.mp h
  unfold sample reader
  rw [e]
  exact zeros_law _ _

theorem positive_law (h : 0 < q.N) (u : ℕ) :
    LeafBatch.joint (q.request h) u = marks q.sample u := producer_law ..

/-- No payload bits, even for many arrivals. The route cost still
includes the root digit and the side bit of every digit. -/
theorem counts (h : q.N = 0) (p k u : ℕ) :
    q.reader.count = 0 ∧ q.reader.count*u = 0 ∧
    recordBits 0 p k*u + q.reader.count*u = recordBits q.reader.count p k*u ∧
    recordBits q.reader.count p k*u = (k+1)*(p+1)*u := by
  rw [(q.empty h).1]
  simp [Front.recordBits_eq]

theorem tree_counts (h : q.N = 0) (k w rounds : ℕ) :
    Front.totalBits d r (15*d+r) k w q.reader.count =
      Front.totalBits d r (15*d+r) k w 0 ∧
    Front.totalBits d r (15*d+r) k w q.reader.count rounds =
      rounds * (15*d*r + 2^(15*d+r-d+4*w) * ((k+1)*(2*(k+1)+1))) := by
  rw [(q.empty h).1,Front.totalBits_eq]
  simp

end Source

theorem empty_series (A : Spec.Basis D (15*d+r)) (hk : c ≤ 15*d+r)
    (t : Fin D → ℚ) (Q : ℚ) (orig i J : ℕ) (M : Maps (15*d) r) (u : ℕ) :
    let reader := SeriesRows.prepare A hk t Q orig i J []
    reader.count = 0 ∧ reader.count*u = 0 ∧
    PMF.pure (zeros (15*d+r) u) =
      iidList ((CVP.Poisson.uniform (Bits reader.count)).map (reader.read M)) u :=
  ⟨rfl,Nat.zero_mul _,(zeros_law _ _).symm⟩

abbrev Routes (p : ℕ) := List (Record (Nat.pow 2 p) Unit)
abbrev Seed (p k u : ℕ) := Bits (recordBits 0 p k*u)

theorem routes_length (t : Seed p k u) : (SplitPaths.routes p k u t).length = u :=
  Front.readList_length ..

theorem paths_length (t : Seed p k u) : (SplitPaths.paths p k u t).length = u := by
  rw [SplitPaths.paths,List.length_map,routes_length]

theorem full_depth (t : Seed p k u) :
    ∀ x ∈ SplitPaths.routes p k u t, x.inner.length = k := by
  induction u with
  | zero => simp [SplitPaths.routes,readList]
  | succ u ih =>
    rw [SplitPaths.routes,readList,List.forall_mem_cons]
    exact ⟨RouteTape.inner_length _ _,ih _⟩

theorem ordered (t : Seed p k u) {xs : List (Row n)} (len : xs.length = u) :
    let rs := SplitPaths.routes p k u t
    let recs := List.zipWith SplitPaths.put xs rs
    recs.length = u ∧ recs.map RouteLayer.pack = (SplitPaths.paths p k u t).zip xs ∧
      (recs.map RouteLayer.pack).length = u := by
  intro rs recs
  have h : recs.length = u := by
    rw [show recs = List.zipWith SplitPaths.put xs rs from rfl,List.length_zipWith,
      len,show rs.length = u from routes_length t,min_self]
  exact ⟨h,SplitPaths.ordered ..,by rw [List.length_map,h]⟩

theorem route_after_empty (f : Bits B → Row n) (zero : marks f u = PMF.pure (zeros n u))
    (p k : ℕ) :
    (CVP.Poisson.uniform (Bits (recordBits B p k*u))).map (readList (readRecord p f k) u) =
      (SplitPaths.routeLaw p k u).map (List.zipWith SplitPaths.put (zeros n u)) := by
  rw [SplitPaths.record_law,← marks,zero,PMF.pure_bind]

#print axioms Source.reader
#print axioms Source.sample
#print axioms empty_series
#print axioms producer_law
#print axioms Source.counts
#print axioms Source.tree_counts
#print axioms ordered
#print axioms full_depth
#print axioms route_after_empty

end CVPRelease.ZeroMarks
