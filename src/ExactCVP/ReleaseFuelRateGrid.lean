import ExactCVP.ReleaseFuelRateReturn

/-! # Actual square-grid words and the two unreduced tolerance ports -/
namespace CVPRelease.FuelRate

open LinftySVP.Algorithm (Program Memory bits)
open RSA.RAM.Lib (WordsAt)
open Spec (Basis Coeff cvpBits)
open CVP.Parameters (Schedule Cost cold hot labels table)
open InputBounds (W BeforeTables)
open GridSolve (decode)
open ForestInput (prefixOf raw moving)
open ActualTags (tolerance queries)
open CorrSpace (Plan)
open Grid (Width)

variable {m n L k d i p pc a : ℕ} {sch : Schedule} {B A : Basis m n}
  {st : CVPBase.LLLState m n} {t y : Fin m → ℚ} {g u : Width}
  {us xs : List (Coeff n)} {S : Program} {U : Cost}

/-- Filter the very pairs stored by GridRAM. This retains ordering,
duplicate occurrences, and common factors of the two words. -/
def scales (A : Basis m n) (d : ℕ) :=
  (GridRAM.output A).filter fun g => GridSolve.allowed A d (decode g)

theorem scales_eq (A : Basis m n) (d : ℕ) :
    (scales A d).map decode = GridSolve.positions A d := by
  unfold scales GridSolve.positions GridSolve.widths GridRAM.output
  rw [List.filter_map]
  rfl

theorem scales_length (A : Basis m n) (d : ℕ) :
    (scales A d).length = (GridSolve.positions A d).length := by
  rw [← scales_eq,List.length_map]

theorem position (hg : g ∈ scales A d) : decode g ∈ GridSolve.positions A d :=
  (scales_eq A d) ▸ List.mem_map.mpr ⟨g,hg,rfl⟩

/-- The retained occurrence has a real source pair in every packed image. -/
theorem stored {v : Memory} (data : WordsAt v p (GridRAM.pack (GridRAM.output A)))
    (hg : g ∈ scales A d) :
    ∃ j < (GridRAM.output A).length, GridRAM.PairAt v (p+2*j) g ∧
      GridArgs.ratioAt v (p+2*j) = decode g := by
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp hg).1
  have pair := (GridRAM.pack_iff _).mp data j hj
  rw [eq] at pair
  exact ⟨j,hj,pair,by rw [GridArgs.ratioAt_eq,GridSolve.decode_eq,pair.1,pair.2,
    Int.cast_natCast,Int.cast_natCast]⟩

theorem actual_pair (h : BeforeTables B t st L k) (hg : g ∈ GridRAM.output st.basis) :
    0 < g.1 ∧ 0 < g.2 ∧ g.1.size ≤ W L ∧ g.2.size ≤ W L ∧
    ∀ c : Schedule, (labels c n * g.1).size ≤ W L := by
  obtain ⟨pos,den⟩ := InputBounds.square_positive hg
  obtain ⟨x,y⟩ := InputBounds.square_fields h.original.rows h.original.cols h.state.wire hg
  have upper : 142 * InputBounds.base L ^ 9 ≤ W L :=
    InputBounds.power_le_W L (by decide) (by decide)
  refine ⟨pos,den,x.trans upper,y.trans upper,fun c => ?_⟩
  have l := (FinishRate.size_self (labels c n)).trans ((InputBounds.labels_le c n).trans
    ((InputBounds.to_base h.original.cols).trans (InputBounds.le_power L (d := 9) (by decide))))
  exact (FinishRate.size_mul ..).trans
    ((show (labels c n).size + g.1.size ≤ 143 * InputBounds.base L ^ 9 by omega).trans
      (InputBounds.power_le_W L (by decide) (by decide)))

theorem margin_eq (sch : Schedule) (n : ℕ) (u : Width) :
    ((((labels sch n * u.1 : ℕ) : ℤ) : ℚ) / ((u.2 : ℤ) : ℚ)) =
      tolerance sch n (decode u) := by
  rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_mul, mul_div_assoc,
    ActualTags.tolerance_eq,GridSolve.decode_eq]

/-- Canonical and transmitted widths are separate conclusions. A zero
label count leaves the original positive denominator in register 135. -/
theorem handoff (h : BeforeTables B t st L k) (hu : u ∈ scales st.basis (cold sch n))
    {v : Memory} (ht : GridArgs.Tolerance sch n u.1 u.2 v) :
    let δ := tolerance sch n (decode u)
    v 134 = ((labels sch n * u.1 : ℕ) : ℤ) ∧ v 135 = (u.2 : ℤ) ∧
    0 < v 135 ∧ GridArgs.ratioAt v 134 = δ ∧ bits (v 134) ≤ W L ∧ bits (v 135) ≤ W L ∧
    δ.num.natAbs.size ≤ W L ∧ δ.den.size ≤ W L := by
  intro δ
  obtain ⟨_,_,_,den,num⟩ := actual_pair h (List.mem_filter.mp hu).1
  have norm := ((h.grid.position (position hu)).1.tolerance sch).2.size
  refine ⟨ht.target.1,ht.target.2,ht.positive,ht.decode,?_,?_,norm⟩
  · rw [ht.target.1]; exact num sch
  · rw [ht.target.2]; exact den

/-- Placement and allocation choices may vary independently at each site. -/
structure Site where
  plan : Plan
  p : ℕ
  pc : ℕ

def request (site : Site) (A : Basis m n) (t : Fin m → ℚ) (us xs : List (Coeff n))
    (g : Width) (a d : ℕ) (b q : ℤ) : Call :=
  ⟨m,n,site.plan,A,t,prefixOf A d 4 us,xs,site.p,a,d,g.1,g.2,b,q,site.pc⟩

def direct (site : Site) (A : Basis m n) (t : Fin m → ℚ) (sch : Schedule)
    (us xs : List (Coeff n)) (u : Width) :=
  request site A t us xs u (n-labels sch n) (cold sch n) 0 1

def query (A : Basis m n) (t : Fin m → ℚ) (w : Fin n → Bool) (right : Bool) :=
  if right then (queries A t w).2 else (queries A t w).1

def warm (site : Site) (A : Basis m n) (t : Fin m → ℚ) (sch : Schedule)
    (us xs : List (Coeff n)) (u g : Width) (w : Fin n → Bool) (right : Bool) :=
  request site A (query A t w right) us xs g (table n) (hot sch n)
    (labels sch n * u.1 : ℕ) u.2

/-- Support determines the numerical bounds and the positivity of the
two raw scale words and the tolerance denominator before placement. -/
structure Issued (c : Call) (L : ℕ) : Prop where
  data : FinishRate.GridBounds c.tail L
  valid : 0 < c.x ∧ 0 < c.y
  x : c.x.size ≤ W L
  y : c.y.size ≤ W L
  pos : 0 < c.q

variable {c : Call}

theorem Issued.ready {s : LinftySVP.Algorithm.State} (h : Issued c L) (load : Loaded c s) :
    Ready c s := ⟨load,h.valid,h.pos⟩

theorem fits_margin {b q : ℤ} (hb : b.natAbs.size ≤ W L) (hq : q.natAbs.size ≤ W L)
    (pos : 0 < q) : Spine.Fits (W L) ((b : ℚ) / (q : ℚ)) := by
  have fit := InputBounds.fits_ratio (Int.natAbs_pos.mpr pos.ne') hb hq
  rw [← Int.cast_natCast q.natAbs,Int.natAbs_of_nonneg pos.le] at fit
  exact fit

theorem Issued.normalized (h : Issued c L) :
    Spine.Fits (W L) c.scale ∧ Spine.Fits (W L) c.margin := by
  have scale := InputBounds.fits_ratio (a := (c.x : ℤ)) h.valid.2
    (by rw [Int.natAbs_natCast]; exact h.x) h.y
  rw [Int.cast_natCast] at scale
  exact ⟨scale,fits_margin h.data.b h.data.q h.pos⟩

theorem Issued.widths (h : Issued c L) :
    (cvpBits c.A c.t).length ≤ W L ∧ CorrFuel.inputLength c.A ≤ W L ∧
    c.x.size ≤ W L ∧ c.y.size ≤ W L ∧ c.b.natAbs.size ≤ W L ∧ c.q.natAbs.size ≤ W L ∧
    0 < c.common ∧ c.common.size ≤ W L ∧ c.portBits ≤ c.n + 3*W L ∧
    c.cap ≤ FinishRate.capLimit c.n L ∧
    FinishRate.rowWidth c.result ≤ max (FinishRate.rootLimit c.n L) (W L) +
      (FinishRate.capLimit c.n L).size + 1 := by
  have wire : (cvpBits c.A c.t).length ≤ W L := h.data.wire
  have e : c.common.size ≤ W L := (Twice.denominator_bits c.A c.t).trans wire
  have b : c.b.natAbs.size ≤ W L := h.data.b
  have q : c.q.natAbs.size ≤ W L := h.data.q
  have cap : c.cap ≤ FinishRate.capLimit c.n L := h.data.cap
  refine ⟨wire,(matrix_length _ _).trans wire,h.x,h.y,b,q,
    CVPBase.Distance.denominator_pos ..,e,?_,cap,c.coords.trans ?_⟩
  · have a : c.a.size ≤ c.n := (FinishRate.size_self _).trans h.data.a
    change c.a.size + c.common.size + c.b.natAbs.size + c.q.natAbs.size ≤ _
    omega
  · exact Nat.add_le_add_right (Nat.add_le_add (max_le_max h.data.roots h.data.moves)
      (Nat.size_le_size cap)) _

/-- The suffix estimates transport across arbitrary representations of
the same margin. The width proof here uses the actual integer ports. -/
theorem issued (ok : Regime.Valid sch n) (h : BeforeTables B t st L k)
    (target : InputBounds.Target st.basis y L) (hg : g ∈ scales st.basis d)
    (ha : a ≤ n) (hu : us ∈ (moving st.basis RecPlan.fair (NetCall.service S U) sch 4).support)
    (hx : xs ∈ (raw st.basis y (decode g) RecPlan.fair d a 4).support)
    (site : Site) {b q : ℤ} (hb : b.natAbs.size ≤ W L) (hq : q.natAbs.size ≤ W L)
    (pos : 0 < q) : Issued (request site st.basis y us xs g a d b q) L := by
  obtain ⟨vx,vy,x,yb,_⟩ := actual_pair h (List.mem_filter.mp hg).1
  have data := FinishRate.issued ok h target (position hg) (fits_margin hb hq pos)
    ha hu hx site.plan (site.pc+107)
  refine ⟨⟨data.rows,data.wire,data.a,data.d,hb,hq,data.roots,data.moves,data.R,data.K,?_⟩,
    ⟨vx,vy⟩,x,yb,pos⟩
  change CleanList.cap st.basis d ((g.1:ℚ)/g.2) ≤ FinishRate.capLimit n L
  rw [← GridSolve.decode_eq]
  exact data.cap

theorem cold_issued (ok : Regime.Valid sch n) (h : BeforeTables B t st L k)
    (first : u ∈ scales st.basis (cold sch n))
    (hu : us ∈ (moving st.basis RecPlan.fair (NetCall.service S U) sch 4).support)
    (hx : xs ∈ (raw st.basis t (decode u) RecPlan.fair (cold sch n) (n-labels sch n) 4).support)
    (site : Site) : Issued (direct site st.basis t sch us xs u) L :=
  issued ok h h.targets.direct first (Nat.sub_le ..) hu hx site (Nat.zero_le _)
    (InputBounds.W_pos L) (by decide)

theorem hot_issued (ok : Regime.Valid sch n) (h : BeforeTables B t st L k)
    (first : u ∈ scales st.basis (cold sch n)) (second : g ∈ scales st.basis (hot sch n))
    (w : Fin n → Bool) (right : Bool)
    (hu : us ∈ (moving st.basis RecPlan.fair (NetCall.service S U) sch 4).support)
    (hx : xs ∈ (raw st.basis (query st.basis t w right) (decode g)
      RecPlan.fair (hot sch n) (table n) 4).support)
    (site : Site) : Issued (warm site st.basis t sch us xs u g w right) L := by
  have target : InputBounds.Target st.basis (query st.basis t w right) L := by
    cases right
    · exact (h.targets.warm w).1
    · exact (h.targets.warm w).2
  obtain ⟨_,pos,_,den,num⟩ := actual_pair h (List.mem_filter.mp first).1
  exact issued ok h target second (by unfold table; omega) hu hx site
    (num sch) den (by exact_mod_cast pos)

theorem direct_result (site : Site) (A : Basis m n) (t : Fin m → ℚ) (sch : Schedule)
    (us xs : List (Coeff n)) (u : Width) :
    (direct site A t sch us xs u).result =
      ListProgram.finish A t (decode u) 0 (cold sch n) (n-labels sch n) 4 (us,xs) := by
  simp only [direct,request,Call.result,Call.scale,Call.margin,GridSolve.decode_eq,
    Int.cast_zero,zero_div]
  rfl

theorem warm_result (site : Site) (A : Basis m n) (t : Fin m → ℚ) (sch : Schedule)
    (us xs : List (Coeff n)) (u g : Width) (w : Fin n → Bool) (right : Bool) :
    (warm site A t sch us xs u g w right).result =
      ListProgram.finish A (query A t w right) (decode g) (tolerance sch n (decode u))
        (hot sch n) (table n) 4 (us,xs) := by
  simp only [warm,request,Call.result,Call.scale,Call.margin,margin_eq,← GridSolve.decode_eq]
  rfl

#print axioms scales
#print axioms request
#print axioms direct
#print axioms warm
#print axioms stored
#print axioms actual_pair
#print axioms handoff
#print axioms Issued.widths
#print axioms cold_issued
#print axioms hot_issued
#print axioms direct_result
#print axioms warm_result

end CVPRelease.FuelRate
