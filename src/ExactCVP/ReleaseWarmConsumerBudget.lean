import ExactCVP.ReleaseWarmConsumerHeader

/-!
# From a uniform post-header bill to both warm calls

The layout is proved once at any cursor allowed by the pair allocator.
It comes from the real setup, before quantifying over the state in
`HotPair.Budget`. That quantifier needs only the PC and the list equality.
-/

namespace CVPRelease.WarmConsumer

open LinftySVP.Algorithm (State Program)
open CVP.Parameters (Schedule Cost Fits labels)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes)
open ReleaseImage (current hotArgs Source)
open ListHeaders (Side)
open TapeRAM (Tape)
open HotPair (listPC allowance atFree)
open HotSetup (finish)
open TrialStock (atReg)
open TrialTable (coldPairs hotPairs)
open GridRAM (PairAt)

variable {m n p f b J F pc grant width G : ℕ} {A : Basis m n} {t : Fin m → ℚ}
  {x : Tapes n} {us : List (Coeff n)} {w : Tape n} {c : Schedule}
  {u q : Grid.Width} {side : Side} {P Z : Program} {s z y : State}
  {cap listTime : Cost} {ρ δ : ℝ} {T : ℕ → ℕ} {growth : TrialFold.Fees}

/-- The two stack reservations and two grants, starting above both caches. -/
def top (f m n grant : ℕ) := allowance (finish f m n) grant

theorem top_eq (J m n grant : ℕ) :
    top (J+38) m n grant = J + (38 + HotSetup.cells m n + 18 + grant + 8 + grant) := by
  rw [top, allowance, HotSetup.finish_add]
  omega

/-- The post-setup layout at any allowable LIST entry, with the original
basis pointer and the side-specific packed columns and cache. -/
theorem layout (r : HotPair.Setup (current A x) t w p f b us
    (hotArgs c n us.length J u q) s y) (side : Side) (low : finish f m n ≤ F) :
    Layout (request c A t x us u q w p f side) F
      (side.view f (current A x) t w).columns (side.cache f m n) := by
  have e := HotPair.layout r side low
  have hi : 265 ≤ F := e.columns.trans (Nat.le_of_add_right_le e.columnsEnd)
  exact ⟨hi, e.fields, e.matrix, e.target, e.moves, e.columns, e.cache, e.fieldsEnd,
    e.matrixEnd, e.targetEnd, e.movesEnd, e.columnsEnd, e.cacheEnd⟩

/-- A uniform post-header bill supplies the state-indexed requirements of
the installed invocation, with exactly one header charge. -/
theorem Priced.invoke {B : Basis m n} {v : ListHeaders.View} {a : ListHeaders.Args}
    {r timeLimit : ℕ}
    (bill : Priced P (ListInvoke.request a v B t s.mem) a.F v.columns a.cache
      (s.pc+24) grant timeLimit)
    (head : ListHeaders.price side.variant m n a v s.pc ≤ r) :
    ∃ b, ListInvoke.Rated b side.variant a v B t s P ∧
      ListSpine.HotFee (ListInvoke.request a v B t s.mem) a.F b.extra (a.F+grant)
        b.finish (s.pc+24) ∧
      ListInvoke.cost b side.variant a v B t s ≤ r + timeLimit := by
  obtain ⟨b, rate, fee, paid⟩ := bill
  refine ⟨b, ?_, fee, ?_⟩
  · unfold ListInvoke.Rated
    rw [side.duration]
    exact rate
  · rw [ListInvoke.cost, side.duration]
    exact Nat.add_le_add head paid

/-- Both canonical allocations meet the numerical interface, including
all binary pointer bounds and the actual price of the selected header. -/
theorem bounds (h : Source c A t x us z)
    (hu : u ∈ coldPairs (current A x) c) (hq : q ∈ hotPairs (current A x) c)
    (r : HotPair.Setup (current A x) t w p f b us (hotArgs c n us.length J u q) s y)
    (arena : (top f m n grant).size ≤ cap n (cvpBits A t).length)
    (loc : s.pc.size ≤ cap n (cvpBits A t).length)
    (side : Side) (low : finish f m n ≤ F) (room : F+grant ≤ top f m n grant) :
    let D := request c A t x us u q w p f side
    let v := side.view f (current A x) t w
    let g := v.columns
    let a := side.cache f m n
    let L := (cvpBits A t).length
    Layout D F g a ∧ Sizes D F g a (listPC side y.pc + 24) grant (digits cap n L) ∧
    ListHeaders.price side.variant m n (args c n us.length J u q p f F m side) v
      (listPC side y.pc) ≤ headerTime cap n L := by
  intro D v g a L
  have lay := layout r side low
  have limit : (F+grant).size ≤ digits cap n L :=
    ((Nat.size_le_size room).trans arena).trans (Nat.le_add_right ..)
  have next : y.pc = s.pc+820 := r.ready.pc
  have atSite : (listPC side y.pc + 24).size ≤ digits cap n L := by
    rw [next]
    exact site_size loc le_rfl side
  have sizes := lay.sizes limit atSite
  exact ⟨lay, sizes, header_price h hu hq lay sizes.cursor atSite⟩

/-- The simultaneous result for both sides. No constraint on any state
outside the request and the PC is passed to the numerical premise. -/
theorem of_setup (h : Source c A t x us z)
    (hu : u ∈ coldPairs (current A x) c) (hq : q ∈ hotPairs (current A x) c)
    (r : HotPair.Setup (current A x) t w p f b us (hotArgs c n us.length J u q) s y)
    (arena : (top f m n grant).size ≤ cap n (cvpBits A t).length)
    (loc : s.pc.size ≤ cap n (cvpBits A t).length)
    (pay : Numerical P c A t x us u q w p f y.pc (digits cap n (cvpBits A t).length)
      grant (listTime n (cvpBits A t).length)) :
    HotPair.Budget P (current A x) t w p f (hotArgs c n us.length J u q) us y.pc
      (time cap listTime n (cvpBits A t).length) grant := by
  intro side F state low room here a v target D _start rows
  obtain ⟨lay, sizes, head⟩ := bounds h hu hq r arena loc side low room
  have eq : D = request c A t x us u q w p f side :=
    request_eq (J := J) (F := F) state.mem rows
  have bill := pay side D eq F v.columns a.cache (by rw [eq]; exact lay) (by rw [eq]; exact sizes)
  rw [← here] at head bill
  exact Priced.invoke (a := a) (v := v) (s := state) (t := target) bill head

/-- Apply the result at the paired worker, after its 38-word outer push
and the single cached setup for this tag. The growth entry is `trial`. -/
theorem budget (fit : Fits c ρ δ) (h : Source c A t x us z)
    (hu : u ∈ coldPairs (current A x) c) (hq : q ∈ hotPairs (current A x) c)
    (e : RoundStack.Start P (RoundStart.core c A t x z Z T width G growth)
      (HotPair.program c Z) pc J growth.trial s)
    (pair : PairAt s.mem 152 q) (margin : PairAt s.mem 154 (labels c n * u.1, u.2))
    (r : HotSetup.Ready true s (atReg z.mem 239) (J+38) (cvpBits (current A x) t).length
      (current A x) t w y)
    (arena : (top (J+38) m n grant).size ≤ cap n (cvpBits A t).length)
    (loc : pc.size ≤ cap n (cvpBits A t).length)
    (pay : Numerical P c A t x us u q w (atReg z.mem 239) (J+38) y.pc
      (digits cap n (cvpBits A t).length) grant (listTime n (cvpBits A t).length)) :
    HotPair.Budget P (current A x) t w (atReg z.mem 239) (J+38)
      (hotArgs c n us.length J u q) us y.pc (time cap listTime n (cvpBits A t).length) grant := by
  have start := h.hotStart fit e hu hq pair margin
  exact of_setup h hu hq (start.setup r).1 arena (by rw [e.here]; exact loc) pay

#print axioms top
#print axioms top_eq
#print axioms layout
#print axioms Priced.invoke
#print axioms bounds
#print axioms of_setup
#print axioms budget

end CVPRelease.WarmConsumer
