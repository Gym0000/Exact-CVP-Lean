import ExactCVP.ReleaseFuelRateRates

/-! # The chronological occurrence list underlying GridOrder.turns -/
namespace CVPRelease.FuelRate

open LinftySVP.Algorithm (Program)
open Spec (Basis Coeff)
open CVP.Parameters (Schedule Cost cold hot labels table)
open GridSolve (decode positions)
open ForestInput (raw moving)
open ActualTags (queries tolerance)
open Grid (Width)

variable {m n L k d N i : ℕ} {A B : Basis m n} {t : Fin m → ℚ} {sch : Schedule}
    {us xs : List (Coeff n)} {S : Program} {U : Cost} {st : CVPBase.LLLState m n}

/-- The tag is indexed by trial occurrence so that repeated pairs may
receive unrelated tags. The two sides always receive the same tag. -/
abbrev Tags (n : ℕ) := ℕ → Fin n → Bool

def trials (A : Basis m n) (sch : Schedule) : List (Width × Width) :=
  (scales A (cold sch n)).flatMap fun u =>
    (scales A (hot sch n)).flatMap fun g => List.replicate (repetitions sch n) (u,g)

theorem trial_count (A : Basis m n) (sch : Schedule) :
    (trials A sch).length = (positions A (cold sch n)).length *
      ((positions A (hot sch n)).length * repetitions sch n) := by
  simp only [trials,List.length_flatMap,List.length_replicate,
    List.map_const',List.sum_const_nat,scales_length]

/-- Identify the direct and repeated measures in order, including the
single pure competitor, which performs no list call. -/
theorem chronological (A : Basis m n) (t : Fin m → ℚ) (sch : Schedule)
    (us : List (Coeff n)) (search : Warm.Search n PMF) :
    (scales A (cold sch n)).map (fun u => GridOrder.directLaw A t sch us (decode u)) ++
      PMF.pure 0 :: (trials A sch).map (fun ug =>
        GridOrder.trialLaw A t sch us search (decode ug.1) (decode ug.2)) =
      GridOrder.turns A t sch us search := by
  unfold GridOrder.turns FirstFold.pairPruned FirstFold.blockActs
  rw [← scales_eq,← scales_eq]
  simp only [trials,List.map_flatMap,List.map_replicate,List.flatMap_map,
    List.map_map,Function.comp_def,repetitions]

/-- Each direct occurrence consumes one forest, each trial consumes two. -/
inductive Slot (n : ℕ)
  | first (u : Width)
  | side (u g : Width) (w : Fin n → Bool) (right : Bool)

def hotSlots (A : Basis m n) (sch : Schedule) (tags : Tags n) : List (Slot n) :=
  (trials A sch).zipIdx.flatMap fun z =>
    [.side z.1.1 z.1.2 (tags z.2) false, .side z.1.1 z.1.2 (tags z.2) true]

def slots (A : Basis m n) (sch : Schedule) (tags : Tags n) :=
  (scales A (cold sch n)).map Slot.first ++ hotSlots A sch tags

def directCount (A : Basis m n) (sch : Schedule) := (positions A (cold sch n)).length

def hotCount (A : Basis m n) (sch : Schedule) :=
  directCount A sch * (positions A (hot sch n)).length * (2 * repetitions sch n)

theorem hot_count (A : Basis m n) (sch : Schedule) (tags : Tags n) :
    (hotSlots A sch tags).length = hotCount A sch := by
  simp only [hotSlots,List.length_flatMap,List.length_cons,
    List.length_nil,List.map_const',List.sum_const_nat,List.length_zipIdx,trial_count,
    hotCount,directCount]
  ring

theorem shape (A : Basis m n) (sch : Schedule) (tags : Tags n) :
    (slots A sch tags).length = directCount A sch + hotCount A sch := by
  rw [slots,List.length_append,List.length_map,scales_length,hot_count]
  rfl

theorem counts_at {v : LinftySVP.Algorithm.Memory}
    (out : GridArgs.Counters sch n (GridArgs.height A) v) (tags : Tags n) :
    (slots A sch tags).length = (GridArgs.coldScales A v).length +
      (GridArgs.coldScales A v).length * (GridArgs.hotScales A v).length *
        (2 * (v 125).toNat) := by
  rw [shape, GridArgs.coldScales,GridArgs.hotScales,out.lower,out.upper,out.trials,
    Int.toNat_natCast,Int.toNat_natCast,Int.toNat_natCast]
  rfl

variable {tags : Tags n} {u g : Width} {w : Fin n → Bool} {right : Bool}

theorem first_at (lt : i < directCount A sch) (h : i < (slots A sch tags).length) :
    ∃ u ∈ scales A (cold sch n), (slots A sch tags)[i] = Slot.first u := by
  have a : i < (scales A (cold sch n)).length := by rw [scales_length]; exact lt
  unfold slots at h ⊢
  rw [List.getElem_append_left (by rw [List.length_map]; exact a),List.getElem_map]
  exact ⟨_,List.getElem_mem a,rfl⟩

theorem side_at (le : directCount A sch ≤ i) (h : i < (slots A sch tags).length) :
    ∃ u ∈ scales A (cold sch n), ∃ g ∈ scales A (hot sch n), ∃ w right,
      (slots A sch tags)[i] = Slot.side u g w right := by
  have a : ((scales A (cold sch n)).map (Slot.first (n := n))).length ≤ i := by
    rw [List.length_map,scales_length]
    exact le
  unfold slots at h ⊢
  rw [List.getElem_append_right a]
  have mem : (hotSlots A sch tags)[i-((scales A (cold sch n)).map
      (Slot.first (n := n))).length]'(by rw [List.length_append] at h; omega)
      ∈ hotSlots A sch tags := List.getElem_mem _
  obtain ⟨⟨⟨u,g⟩,j⟩,hj,hx⟩ := List.mem_flatMap.mp mem
  have pair := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj)
  obtain ⟨u',hu,hu'⟩ := List.mem_flatMap.mp pair
  obtain ⟨g',hg,hg'⟩ := List.mem_flatMap.mp hu'
  obtain ⟨_,eq⟩ := List.mem_replicate.mp hg'
  cases eq
  refine ⟨_,hu,_,hg,tags j,?_⟩
  rcases List.mem_cons.mp hx with eq₀ | next
  · exact ⟨false,eq₀⟩
  · exact ⟨true,List.mem_singleton.mp next⟩

namespace Slot

/-- The two warm occurrences have independent raw draws. -/
noncomputable def forest (A : Basis m n) (t : Fin m → ℚ) (sch : Schedule) :
    Slot n → PMF (List (Coeff n))
  | .first u => raw A t (decode u) RecPlan.fair (cold sch n) (n-labels sch n) 4
  | .side _ g w right => raw A (query A t w right) (decode g) RecPlan.fair (hot sch n) (table n) 4

def call (A : Basis m n) (t : Fin m → ℚ) (sch : Schedule) (us xs : List (Coeff n))
    (site : Site) (s : Slot n) : Call :=
  let y := match s with
    | .first _ => t
    | .side _ _ w right => query A t w right
  let args : Width × ℕ × ℕ × ℤ × ℤ := match s with
    | .first u => (u,n-labels sch n,cold sch n,0,1)
    | .side u g _ _ => (g,table n,hot sch n,(labels sch n * u.1 : ℕ),u.2)
  request site A y us xs args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2

def value (A : Basis m n) (t : Fin m → ℚ) (sch : Schedule) (us xs : List (Coeff n)) :
    Slot n → List (Coeff n)
  | .first u => ListProgram.finish A t (decode u) RationalChart.Exact.zero
      (cold sch n) (n-labels sch n) 4 (us,xs)
  | .side u g w right => ListProgram.finish A (query A t w right) (decode g)
      (tolerance sch n (decode u)) (hot sch n) (table n) 4 (us,xs)

theorem result (s : Slot n) (site : Site) :
    (call A t sch us xs site s).result = value A t sch us xs s := by
  cases s
  · exact direct_result ..
  · exact warm_result ..

/-- Unconditional identification with the two kernels before the search.
In particular no relationship between the returned list lengths is used. -/
theorem trial (A : Basis m n) (t : Fin m → ℚ) (sch : Schedule)
    (us : List (Coeff n)) (u g : Width) (w : Fin n → Bool) (search : Warm.Search n PMF) :
    let left := Slot.side u g w false
    let right := Slot.side u g w true
    (forest A t sch left).bind (fun xs => (forest A t sch right).bind fun ys =>
      search w (value A t sch us xs left) (value A t sch us ys right)) =
      Warm.atTag A t (decode u) (decode g) us RecPlan.fair sch search w := by
  intro left right
  change _ = (Warm.make A (decode u) (decode g) us RecPlan.fair sch (queries A t w).1).bind
    (fun xs => (Warm.make A (decode u) (decode g) us RecPlan.fair sch (queries A t w).2).bind
      (fun ys => search w xs ys))
  simp only [Warm.make,ListProgram.given,PMF.monad_map_eq_map,PMF.bind_map]
  rfl

theorem candidate (A : Basis m n) (t : Fin m → ℚ) (sch : Schedule)
    (us : List (Coeff n)) (u : Width) :
    (forest A t sch (.first u)).map (fun xs => CleanList.choose A t
      (value A t sch us xs (.first u))) =
        GridSolve.direct A t RecPlan.fair sch us (decode u) := by
  rw [GridSolve.direct,ListProgram.given,PMF.monad_map_eq_map,PMF.monad_map_eq_map,PMF.map_comp]
  rfl

end Slot

/-- A prefix of the actual list requests. No machine conclusion, layout
restriction, bound on multiplicities, or success event occurs here. -/
structure Scan (A : Basis m n) (t : Fin m → ℚ) (sch : Schedule) (us : List (Coeff n))
    (tags : Tags n) (site : ℕ → Site) (roots : ℕ → List (Coeff n)) (N : ℕ) : Prop where
  length : N ≤ (slots A sch tags).length
  support : ∀ i (hi : i < N),
    roots i ∈ (Slot.forest A t sch ((slots A sch tags)[i]'(hi.trans_le length))).support

/-- Total indexing is used only for finite sums. The default is never
encountered in a Scan, even at rank zero. -/
def turn (A : Basis m n) (sch : Schedule) (tags : Tags n) (i : ℕ) :=
  (slots A sch tags)[i]?.getD (.first (1,1))

def calls (A : Basis m n) (t : Fin m → ℚ) (sch : Schedule) (us : List (Coeff n))
    (tags : Tags n) (site : ℕ → Site) (roots : ℕ → List (Coeff n)) (i : ℕ) :=
  Slot.call A t sch us (roots i) (site i) (turn A sch tags i)

variable {site : ℕ → Site} {roots : ℕ → List (Coeff n)}

theorem Scan.take (h : Scan A t sch us tags site roots N) {j : ℕ} (le : j ≤ N) :
    Scan A t sch us tags site roots j :=
  ⟨le.trans h.length,fun i hi => h.support i (hi.trans_le le)⟩

theorem Scan.issued (ok : Regime.Valid sch n) (h : InputBounds.BeforeTables B t st L k)
    (move : us ∈ (moving st.basis RecPlan.fair (NetCall.service S U) sch 4).support)
    (scan : Scan st.basis t sch us tags site roots N) (hi : i < N) :
    let c := calls st.basis t sch us tags site roots i
    Issued c L ∧ c.n = n ∧ c.p = (site i).p ∧ c.pc = (site i).pc ∧ c.plan = (site i).plan ∧
      (if i < directCount st.basis sch then c.a = n-labels sch n ∧ c.d = cold sch n
       else c.a = table n ∧ c.d = hot sch n) := by
  have len := hi.trans_le scan.length
  have law := scan.support i hi
  simp only [calls,turn,List.getElem?_eq_getElem len,Option.getD_some]
  split
  next lt =>
    obtain ⟨g,hg,eq⟩ := first_at lt len
    rw [eq] at law ⊢
    exact ⟨cold_issued ok h hg move law _,rfl,rfl,rfl,rfl,rfl,rfl⟩
  next ge =>
    obtain ⟨u,hu,g,hg,w,r,eq⟩ := side_at (Nat.le_of_not_gt ge) len
    rw [eq] at law ⊢
    exact ⟨hot_issued ok h hu hg w r move law _,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms trials
#print axioms slots
#print axioms calls
#print axioms chronological
#print axioms shape
#print axioms counts_at
#print axioms Slot.trial
#print axioms Slot.candidate
#print axioms Scan.issued

end CVPRelease.FuelRate
