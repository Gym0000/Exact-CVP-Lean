import ExactCVP.ReleaseSpineBudgetCursor

/-!
# Public contracts for one request

Payment needs only positivity and the computed cut bit. The additional
entry width bounds below use membership in the actual finite input grid.
No semantic test on the quality of a scale is used.
-/

namespace CVPRelease.SpineBudget

open CVPBase (gsLengthSq)
open Spine (Frame)
open SpineLaw (Agreement edges rank confidence joint History Rows Table top)
open RecPlan (fair)
open ForestCost (total)
open Spec (Basis cvpBits)
open CVP.Parameters (Cost HasRate)

variable {p n d a L m : ℕ} {A B : Basis p n} {t : Fin p → ℚ} {q margin : ℚ}
    {back : List (Frame n)} {h : History} {zs : Rows n} {F T : Cost}

/-- The backward list used when no physical readout is supplied. -/
def backwards (A : Basis p n) (q : ℚ) := (Spine.plan (Projector.squares A) q n).reverse

theorem backwards_eq (A : Basis p n) (q : ℚ) :
    backwards A q = (Spine.plan (gsLengthSq A) q n).reverse := by
  rw [backwards, show Projector.squares A = gsLengthSq A from funext (Projector.squares_eq A)]

theorem backwards_law (A : Basis p n) (t : Fin p → ℚ) (pos : 0 < q) :
    Agreement A t q (confidence n) (backwards A q) := by
  rw [backwards_eq]
  exact SpineLaw.agreement A t pos _

/-- This contract quantifies over all joint outcomes and all addresses.
It is independent of the matrix dimensions other than the original rank,
and has no scale membership condition. -/
structure Payment (A : Basis p n) (t : Fin p → ℚ) (q : ℚ) (d a : ℕ)
    (back : List (Frame n)) : Prop where
  positive : 0 < q
  allowed : GridSolve.allowed A d q = true
  law : Agreement A t q (confidence n) back
  cut : 16*d ≤ (Projector.step A q n).cut.val
  saved : rank A q ≤ residual n d
  frames : ∀ f ∈ back.reverse, f.remaining ≤ rank A q
  edges : ∀ f g, (f,g) ∈ SpineLaw.edges back → g.cols ≤ rank A q ∧ g.cols ≤ residual n d
  count : (SpineLaw.edges back).length + 1 = back.length ∧
    (SpineLaw.edges back).length ≤ rank A q
  auxiliary : ∀ base, Counts n d back base
  histories : ∀ h ∈ (joint fair A t (confidence n) back).support,
    HistoryBounds A t q (confidence n) d back h ∧
    ∀ base addr, measure base back (original A q d a addr) h ≤ budget n d a
  outcomes : ∀ {m} (eq : 15*d+m = n) {h zs}, (h,zs) ∈ (request fair eq A t q a back).support →
    Ledger A t q d a back h zs

theorem payment (law : Agreement A t q (confidence n) back) (pos : 0 < q)
    (ok : GridSolve.allowed A d q = true) (a : ℕ) : Payment A t q d a back := by
  refine ⟨pos,ok,law,(filter_cut ok).1,(filter_cut ok).2.2,fun _ hf => outgoing law hf,
    ?_,count law,counts law ok,fun _ mem => ⟨history law ok mem,
      fun base addr => measure_le law ok mem base addr a⟩,fun {_} _ {_ _} mem => ledger law ok mem⟩
  intro f g e
  obtain ⟨_,_,_,_,_,le,save,_⟩ := edge_rank law ok e
  exact ⟨le,save⟩

/-- Main all-history result, even for an arbitrary target and a positive
rational outside the grid. No independence hypothesis is needed here. -/
theorem all_histories (A : Basis p n) (t : Fin p → ℚ) (pos : 0 < q)
    (ok : GridSolve.allowed A d q = true) (a : ℕ) :
    Payment A t q d a (backwards A q) :=
  payment (backwards_law A t pos) pos ok a

theorem Payment.split (payable : Payment A t q d a back) : 15*d+(n-15*d) = n :=
  split_of_allowed payable.allowed

/-- Recover every possible joint witness for a result returned by the
public list program, with arbitrary movement list and margin. -/
theorem Payment.given_iff (payable : Payment A t q d a back) (us : Rows n) (margin : ℚ) :
    zs ∈ (ListProgram.given A t q margin fair d a 4 us).support ↔
    ∃ h roots, (h,roots) ∈ (request fair payable.split A t q a back).support ∧
      ListProgram.finish A t q margin d a 4 (us,roots) = zs := by
  rw [ListProgram.given, PMF.monad_map_eq_map, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨roots,mem,eq⟩
    obtain ⟨old,hm⟩ := (raw_iff payable.law payable.split).mp mem
    exact ⟨old,roots,hm,eq⟩
  · rintro ⟨old,roots,hm,eq⟩
    exact ⟨roots,(raw_iff payable.law payable.split).mpr ⟨old,hm⟩,eq⟩

/-- The output law fixes the actual record order and all prefix costs
at the returned memory, for any cache and any representing seed. -/
theorem output {u r : ℕ} {mem : LinftySVP.Algorithm.Memory} {C : LevelReuse.Cache n}
    {seed : PickScan.Fraction} (out : SpineRAM.Output u r (gsLengthSq A) q C seed mem)
    (pos : 0 < q) (val : (seed.num : ℚ) / seed.den = q) (ok : GridSolve.allowed A d q = true)
    (t : Fin p → ℚ) (a : ℕ) :
    let back := SpineRAM.readBackwards n mem
    Payment A t q d a back ∧ (edges back).length + 1 = (mem 218).toNat ∧
    ∀ i, i+1 < (mem 218).toNat →
      let f := SpineLaw.backFrame n mem (i+1)
      let g := SpineLaw.backFrame n mem i
      (edges back)[i]? = some (f,g) ∧
      (∀ addr, Emission n d f g (ForestArgs.emitArgs n g.cols g.result.index addr)) ∧
      ∀ h ∈ (joint fair A t (confidence n) (back.take (i+1))).support,
        Child A t (confidence n) g (top h) ∧
        (top h).length ≤ rowLimit n d ∧ scans h ≤ recordLimit n d + 1 := by
  intro back
  have law := SpineLaw.output out pos val t (confidence n)
  refine ⟨payment law pos ok a,(SpineLaw.emissions out).1,?_⟩
  intro i hi f g
  have edge := SpineLaw.physical_edge mem n hi
  refine ⟨edge,emission law ok (List.mem_of_getElem? edge),?_⟩
  intro hist hm
  have lt : i < back.length := by
    simp only [back,SpineRAM.readBackwards,List.length_ofFn]
    omega
  have hg : back[i] = g := by
    simp only [back,SpineRAM.readBackwards,List.getElem_ofFn,g,SpineLaw.backFrame]
  obtain ⟨_,cur,_,len,_,_,sz,_⟩ := prefix_bounds law ok lt hm
  rw [hg] at cur
  exact ⟨cur,len,sz⟩

/-- An original-input certificate includes arbitrary arithmetic over the
finite sampler tapes and every partial traversal. -/
structure Original (A : Basis p n) (t : Fin p → ℚ) (q margin : ℚ) (d a L : ℕ)
    (back : List (Frame n)) : Prop extends Payment A t q d a back where
  dimension : p ≤ L
  input : InputBounds.TableInput A t q margin L
  fields : ∀ g ∈ back.reverse, FrameFields A t L g
  prefixes : ∀ i (hi : i < back.length),
    ∀ h ∈ (joint fair A t (confidence n) (back.take (i+1))).support, Cursor A t d L back i hi h
  arithmetic : ∀ {m} (eq : 15*d+m = n) {h zs},
    (h,zs) ∈ (request fair eq A t q a back).support → Arithmetic A t q a L eq back h zs

theorem original_input (hp : p ≤ L) (input : InputBounds.TableInput A t q margin L)
    (law : Agreement A t q (confidence n) back) (ok : GridSolve.allowed A d q = true) (a : ℕ) :
    Original A t q margin d a L back := by
  have fields : ∀ g ∈ back.reverse, FrameFields A t L g := fun _ => frame_fields hp input law
  exact ⟨payment law input.scale.positive ok a,hp,input,fields,
    fun _ hi _ mem => cursor law ok fields hi mem,fun {_} _ {_ _} mem => arithmetic hp input law ok mem⟩

theorem Original.transport (cert : Original A t q margin d a L back)
    {other : List (Frame n)} (law : Agreement A t q (confidence n) other) :
    Original A t q margin d a L other :=
  original_input cert.dimension cert.input law cert.allowed a

/-- Any per-occurrence placement may vary with the history. -/
structure Sites (n : ℕ) where
  base : Frame n → ℕ
  aux : Edge n → Site
  addr : ℕ
  main : Site

def Sites.Fits (s : Sites n) (A : Basis p n) (q : ℚ) (d a : ℕ) (back : List (Frame n))
    (B U : ℕ) : Prop :=
  (∀ e ∈ edges back, (s.aux e).Fits (emitted s.base e) B U) ∧
  s.main.Fits (original A q d a s.addr) B U

/-- Charge all controller prices, a single scan of each shared table,
and a separate allowance for every reserved random bit. -/
def charge (s : Sites n) (eq : 15*d+m = n) (A : Basis p n) (t : Fin p → ℚ)
    (q : ℚ) (a : ℕ) (back : List (Frame n)) (h : History) (U : ℕ) :=
  total (fun e => (s.aux e).price (emitted s.base e)) (edges back) +
    s.main.price (original A q d a s.addr) + scans h * U + requestBits eq A t q back h

def perItem (F T : Cost) : Cost := fun n L => controller F T n L + tapeUnit n L

theorem perItem_rate (hf : HasRate F 0) (ht : HasRate T 0) :
    HasRate (perItem F T) 0 := (controller_rate hf ht).add tapeUnit_rate

theorem Original.charge_le (cert : Original A t q margin d a L back) (ha : a ≤ n)
    {eq : 15*d+m = n} (mem : (h,zs) ∈ (request fair eq A t q a back).support)
    (s : Sites n) (fit : s.Fits A q d a back (F n L) (T n L)) :
    charge s eq A t q a back h (T n L) ≤ budget n d a * perItem F T n L := by
  have calls := controllers cert.law cert.allowed ha ((request_iff eq).mp mem).1
    s.base s.aux s.main fit.1 fit.2
  rw [perItem, Nat.mul_add]
  exact Nat.add_le_add calls (cert.arithmetic eq mem).total

/-- The price is uniform in sites and observations. It is legal to fix
the rates before choosing a rank, bit length or supported history. -/
structure Priced (A : Basis p n) (t : Fin p → ℚ) (q margin : ℚ) (d a L : ℕ)
    (back : List (Frame n)) (F T : Cost) (price : ℕ) : Prop
    extends Original A t q margin d a L back where
  cost : ∀ {m} (eq : 15*d+m = n) {h zs}, (h,zs) ∈ (request fair eq A t q a back).support →
    ∀ s : Sites n, s.Fits A q d a back (F n L) (T n L) →
      charge s eq A t q a back h (T n L) ≤ price

theorem priced (cert : Original A t q margin d a L back) (ha : a ≤ n) (F T : Cost) :
    Priced A t q margin d a L back F T (budget n d a * perItem F T n L) :=
  ⟨cert,fun {_} _ {_ _} mem s fit => cert.charge_le (F := F) (T := T) ha mem s fit⟩

end CVPRelease.SpineBudget
