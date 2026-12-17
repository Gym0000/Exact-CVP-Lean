import ExactCVP.ReleaseRootFeeEstimate

/-! # The original forest and the physical pairs at both kinds of grid entry -/
namespace CVPRelease.RootFee

open CVP.Parameters (Schedule Cost HasRate cold hot table labels)
open Spec (Basis Coeff cvpBits)
open GridSolve (decode)
open LinftySVP.Algorithm (Program bits)
open RootReturn (Data)
open FuelRate (scales query)
open InputBounds (W BeforeTables)
open FinishRate (rowWidth rowWidth_le)
open ForestInput (moving prefixOf)
open SpineBudget (Original coefficients)
open RecPlan (fair)

variable {m n L k d a : ℕ} {c : Schedule} {A G : Basis m n} {t : Fin m → ℚ}
    {D : Data m n} {us raw : List (Coeff n)} {j : Mode} {X : Cost}
    {r margin : ℚ} {back : List (Spine.Frame n)} {st : CVPBase.LLLState m n}
    {u g : Grid.Width} {S : Program} {U : Cost}

/-- An actual original forest outcome determines both required bounds.
The arithmetic and occurrence witnesses use the same history. -/
theorem raw_bounds (orig : Original A t r margin d a L back)
    (draw : raw ∈ (ForestInput.raw A t r fair d a 4).support) :
    raw.length ≤ ForestInput.count n 4 * Front.cap a d (Regime.pad n) ∧
    rowWidth raw ≤ coefficients n L ∧
    ∃ h, (h,raw) ∈ (SpineBudget.request fair orig.split A t r a back).support ∧
      SpineBudget.Ledger A t r d a back h raw ∧
      SpineBudget.Arithmetic A t r a L orig.split back h raw := by
  obtain ⟨h,mem⟩ := (SpineBudget.raw_iff orig.law orig.split).mp draw
  have ledger := orig.outcomes orig.split mem
  have ar := orig.arithmetic orig.split mem
  exact ⟨(ledger.list 0).2.1,rowWidth_le.mpr ar.signed,h,mem,ledger,ar⟩

/-- Supported roots with arbitrary corrections and arbitrary representations
of the scale and margin. The performance bound needs no equality on the margin. -/
theorem of_original (orig : Original D.A D.t r margin (depth c n j) (allowance c n j) L back)
    (draw : raw ∈ (ForestInput.raw D.A D.t r fair (depth c n j) (allowance c n j) 4).support)
    (de : D.d = depth c n j) (al : D.a = allowance c n j)
    (ratio : (D.x:ℚ)/D.y = r) (post : Posted D (X n L))
    (len : D.us.length ≤ moves L (depth c n j)) (corr : rowWidth D.us ≤ X n L) :
    Input j c X L D raw := by
  obtain ⟨count,width,_⟩ := raw_bounds orig draw
  exact ⟨de,al,orig.dimension,orig.input.target.length,ratio.symm ▸ orig.input.scale.fits,
    post,count,len,width,corr⟩

/-- Four independently placed physical sources. -/
structure Location where
  fields : ℕ
  matrix : ℕ
  target : ℕ
  moves : ℕ

def direct (loc : Location) (A : Basis m n) (t : Fin m → ℚ) (c : Schedule)
    (us : List (Coeff n)) (u : Grid.Width) : Data m n :=
  ⟨A,t,prefixOf A (cold c n) 4 us,loc.fields,loc.matrix,loc.target,loc.moves,
    cold c n,n-labels c n,u.1,u.2,0,1⟩

def shifted (loc : Location) (A : Basis m n) (t : Fin m → ℚ) (c : Schedule)
    (us : List (Coeff n)) (u g : Grid.Width) (w : Fin n → Bool) (right : Bool) : Data m n :=
  ⟨A,query A t w right,prefixOf A (hot c n) 4 us,loc.fields,loc.matrix,loc.target,loc.moves,
    hot c n,table n,g.1,g.2,(labels c n * u.1 : ℕ),u.2⟩

/-- The unnormalized list at the cold site, before the final stable choice. -/
theorem direct_output (loc : Location) (A : Basis m n) (t : Fin m → ℚ) (c : Schedule)
    (us raw : List (Coeff n)) (u : Grid.Width) :
    (direct loc A t c us u).out raw =
      ListProgram.finish A t (decode u) 0 (cold c n) (n-labels c n) 4 (us,raw) := by
  let D := direct loc A t c us u
  rw [output_eq _ 0 0 raw 0]
  exact FuelRate.direct_result ⟨D.plan 0 0,D.fields,0+46⟩ A t c us raw u

theorem shifted_output (loc : Location) (A : Basis m n) (t : Fin m → ℚ) (c : Schedule)
    (us raw : List (Coeff n)) (u g : Grid.Width) (w : Fin n → Bool) (right : Bool) :
    (shifted loc A t c us u g w right).out raw =
      ListProgram.finish A (query A t w right) (decode g) (ActualTags.tolerance c n (decode u))
        (hot c n) (table n) 4 (us,raw) := by
  let D := shifted loc A t c us u g w right
  rw [output_eq _ 0 0 raw 0]
  exact FuelRate.warm_result ⟨D.plan 0 0,D.fields,0+46⟩ A t c us raw u g w right

/-- Original wire indexed allowance for the pairs and all move coordinates. -/
def dataWidth : Cost := fun _ L => W L

theorem dataWidth_rate : HasRate dataWidth 0 := InputBounds.W_rate

theorem cold_input (h : BeforeTables G t st L k) (first : u ∈ scales st.basis (cold c n))
    (move : us ∈ (moving st.basis fair (NetCall.service S U) c 4).support)
    (draw : raw ∈ (ForestInput.raw st.basis t (decode u) fair (cold c n) (n-labels c n) 4).support)
    (loc : Location) : Input .cold c dataWidth L (direct loc st.basis t c us u) raw := by
  have orig := (SpineBudget.filtered h.original.rows h.tables (FuelRate.position first)
    (n-labels c n)).1
  obtain ⟨_,_,x,y,_⟩ := FuelRate.actual_pair h (List.mem_filter.mp first).1
  obtain ⟨count,width⟩ := FinishRate.transmitted h.movement move (cold c n)
  exact of_original orig draw rfl rfl (GridSolve.decode_eq u).symm
    ⟨x,y,Nat.zero_le _,by simp only [direct,dataWidth]; exact (by decide : (1:ℤ).natAbs.size ≤ 1).trans (InputBounds.W_pos L)⟩ count width

theorem hot_input (h : BeforeTables G t st L k) (first : u ∈ scales st.basis (cold c n))
    (second : g ∈ scales st.basis (hot c n)) (w : Fin n → Bool) (right : Bool)
    (move : us ∈ (moving st.basis fair (NetCall.service S U) c 4).support)
    (draw : raw ∈ (ForestInput.raw st.basis (query st.basis t w right) (decode g)
      fair (hot c n) (table n) 4).support)
    (loc : Location) :
    Input .hot c dataWidth L (shifted loc st.basis t c us u g w right) raw := by
  have both := (SpineBudget.filtered h.original.rows h.tables (FuelRate.position second)
    (table n)).2 c w _ (List.mem_filter.mp (FuelRate.position first)).1
  have orig : Original st.basis (query st.basis t w right) (decode g)
      (ActualTags.tolerance c n (decode u)) (hot c n) (table n) L
      (SpineBudget.backwards st.basis (decode g)) := by
    cases right
    · exact both.1
    · exact both.2
  obtain ⟨_,_,x,y,_⟩ := FuelRate.actual_pair h (List.mem_filter.mp second).1
  obtain ⟨_,_,_,den,num⟩ := FuelRate.actual_pair h (List.mem_filter.mp first).1
  obtain ⟨count,width⟩ := FinishRate.transmitted h.movement move (hot c n)
  exact of_original orig draw rfl rfl (GridSolve.decode_eq g).symm
    ⟨x,y,num c,den⟩ count width

/-- The public length in this width bound precedes preprocessing and the query shift. -/
theorem canonical_digits (ind : LinearIndependent ℚ G.col)
    (state : st ∈ (Greedy.law G (Driver.rounds n) S U).support)
    (move : us ∈ (moving st.basis fair (NetCall.service S U) c 4).support)
    (first : u ∈ scales st.basis (cold c n)) (t : Fin m → ℚ) (loc : Location) :
    let A := st.basis
    let b := digits dataWidth n (cvpBits G t).length
    (∀ xs ∈ (ForestInput.raw A t (decode u) fair (cold c n) (n-labels c n) 4).support,
      ∀ i, bits ((direct loc A t c us u).answer xs i) ≤ b) ∧
    (∀ g ∈ scales A (hot c n), ∀ (w : Fin n → Bool) (side : Bool),
      ∀ xs ∈ (ForestInput.raw A (query A t w side) (decode g) fair (hot c n) (table n) 4).support,
      ∀ y ∈ (shifted loc A t c us u g w side).out xs, ∀ i, bits (y i) ≤ b) := by
  have h := (InputBounds.of_support ind t state).toBeforeTables
  exact ⟨fun _ draw => (cold_input h first move draw loc).signed_output.2,
    fun _ second w side _ draw => (hot_input h first second w side move draw loc).signed_output.1⟩

#print axioms direct
#print axioms shifted
#print axioms dataWidth
#print axioms raw_bounds
#print axioms of_original
#print axioms direct_output
#print axioms shifted_output
#print axioms cold_input
#print axioms hot_input
#print axioms canonical_digits

end CVPRelease.RootFee
