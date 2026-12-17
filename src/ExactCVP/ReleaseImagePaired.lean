import ExactCVP.ReleaseImageGrants

/-! # Reduce the paired branch estimate to the price of one list at either side -/
namespace CVPRelease.ReleaseImage
open LinftySVP.Algorithm (Program State bits)
open CVP.Parameters (Schedule Cost Fits HasRate alpha gamma labels)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open HotSetup (finish)
open HotPair (allowance)
open RoundStart (baseWidth capacity)
open TrialStock (atReg)
open TapeRAM (Tape)
open GridRAM (PairAt)

variable {a : Grants} {c : Schedule} {ρ δ : ℝ} {D H U : Cost} {S Z : Program}
    {m n K L F : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {z s v : State} {T : ℕ → ℕ} {u q : Grid.Width}

abbrev Active (a : Grants) (c : Schedule) (S Z : Program) (T : ℕ → ℕ) (A : Basis m n)
    (t : Fin m → ℚ) (x : Tapes n) (z : State) (F : ℕ) (s : State) :=
  RoundStack.Start (compile c S Z) (actual (a.plan c) c A t x z Z T)
    (HotPair.program c Z) (atPair c Z z) F ((a.plan c).hotCells n (cvpBits A t).length) s

def WarmLists (a : Grants) (c : Schedule) (S Z : Program) (T : ℕ → ℕ)
    (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n) (us : List (Coeff n))
    (z : State) (H : Cost) : Prop :=
  let B := current A x
  let L := (cvpBits A t).length
  ∀ F s u q, u ∈ TrialTable.coldPairs B c → q ∈ TrialTable.hotPairs B c →
    Active a c S Z T A t x z F s → PairAt s.mem 152 q → PairAt s.mem 156 u →
    PairAt s.mem 154 (labels c n*u.1,u.2) →
    ∀ tag v, HotSetup.Ready true s (atReg z.mem 239) (F+38) (cvpBits B t).length B t tag v →
    HotPair.Budget (compile c S Z) B t tag (atReg z.mem 239) (F+38)
      (hotArgs c n us.length F u q) us v.pc (H n L) (a.hot n L)

theorem paired_bound (fit : Fits c ρ δ) (valid : Bounded a) (hist : History A t S U x us c)
    (src : Source c A t x us z) (loc : z.pc = RoundStart.start S)
    (lists : WarmLists a c S Z T A t x us z H) (K : ℕ) :
    let L := (cvpBits A t).length
    let p := a.plan c
    let g := p.growth n L
    Paired (compile c S Z) Z T K c A t x us z (p.width n L) (capacity z.mem g) g
      (atPair c Z z) (pairedCost a c S Z K H n L) := by
  intro L p g F s u q left right start pair before margin
  have active : Active a c S Z T A t x z F s := start
  let W := activeBits p c S Z
  let N := a.hot n L
  let cap := F+p.hotCells n L
  let search := HotPair.searchCost c Z K OrientRate.dataWidth W n L
  let work := H n L+H n L+HeaderFee.Over (W n L)+search
  have rates := active_rate (valid.valid fit) fit S Z
  have top : cap.size ≤ W n L := (src.live_width active).2.2
  have link : bits (s.mem 257) ≤ W n L := (src.live_width active).2.1
  have last : allowance (finish (F+38) m n) N + 1 + OrientRate.G c OrientRate.dataWidth n L ≤ cap :=
    (room a c hist.facts.original.rows F).1
  have inside : finish (F+38) m n ≤ cap := (room a c hist.facts.original.rows F).2.1
  have old : F+38 ≤ cap := (room a c hist.facts.original.rows F).2.2
  have saved : (allowance (finish (F+38) m n) N + 1).size ≤ W n L :=
    (Nat.size_le_size ((Nat.le_add_right ..).trans last)).trans top
  have head := src.hotStart fit start left right pair margin
  have host : (compile c S Z).length.size ≤ W n L := (active_le p c S Z n L).2.2.2.2
  have atCode : s.pc+820+20979+18 ≤ (compile c S Z).length := by
    rw [active.here]; exact atPair_le c Z loc
  refine ⟨work,?_,?_⟩
  · intro tag v ready
    have sc := (head.setup ready).2
    have copies := src.bank left right active head ready inside
    have site : (v.pc+20979+18).size ≤ W n L := by
      rw [show v.pc = s.pc+820 from ready.pc]
      exact (Nat.size_le_size atCode).trans host
    have tagWidth : bits (v.mem 257) ≤ W n L := by rw [ready.kept.marker];exact link
    have upper := lists F s u q left right active pair before margin tag v ready
    have digits : OrientRate.dataWidth n L + 3 ≤ p.width n L := Nat.le_add_left ..
    refine ⟨H n L,N,search,upper,?_,?_⟩
    · exact HotPair.search_paid fit OrientRate.dataWidth_rate rates src.positive sc
        hist.scale.1 hist.scale.2 (hist.rows src right u F tag) saved tagWidth site host last digits
    · have low := (Nat.size_le_size (Nat.le_succ (allowance (finish (F+38) m n) N))).trans saved
      exact Nat.add_le_add_right (HeaderFee.total_le copies low (H n L) (H n L)) search
  · have pos : s.pc.size ≤ W n L :=
      (Nat.size_le_size (by omega : s.pc ≤ (compile c S Z).length)).trans host
    exact Nat.add_le_add_right (HotPrice.price_le (U:=W) (V:=W) (t:=t) hist.full x
      ((Nat.size_le_size old).trans top) pos) work

#print axioms paired_bound
end CVPRelease.ReleaseImage
