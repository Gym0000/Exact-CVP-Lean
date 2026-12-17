import ExactCVP.ReleaseRoundArenaHeader

/-!
# Constructing the actual controller parameters

The proof index records the two unmodified arrays in occurrence order.
The independent allowance for scorer data can be widened without changing
any allocation or address bound.
-/
namespace CVPRelease.RoundArena

open CVP.Parameters (Schedule Cost HasRate cold hot labels)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open LinftySVP.Algorithm (Program Memory State)
open RoundImage (Core Tables)
open TrialTable (coldPairs hotPairs copies)

variable {m n L w a b f : ℕ} {c : Schedule} {p : Plan}
    {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n} {us : List (Coeff n)}
    {z s y : State} {P : Program}

/-- The common time-independent data allowance. A caller can add any
extra scorer width to cover its own direct result. -/
def Plan.words (p : Plan) : Cost := fun n L =>
  2*(InputBounds.W L + L) + n + FilterWidths.width n L + (p.B n L + 3)

theorem Rates.words (h : Rates p) : HasRate p.words 0 :=
  (((LinkRate.scale_rate 2 (InputBounds.W_rate.add LinkRate.length_rate)).add
    LinkRate.rank_rate).add FilterWidths.width_rate).add (h.data.add (LinkRate.const_rate 3))

/-- The references are mathematical descriptors, recovered from one
specific materialized table. They are not parameters of the program. -/
noncomputable def references (c : Schedule) (B : Basis m n) (u : Memory) : Tables :=
  let X := (u 131).toNat
  ⟨X, GridSwitch.upperBase B c X, coldPairs B c, hotPairs B c, copies c n, labels c n⟩

theorem references_match (c : Schedule) (B : Basis m n) (u : Memory) :
    Matches (references c B u) c B u := ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The origin of z is the table, and v is the state at RoundImage.boot.
Read matrix and transport bases from their current registers. -/
noncomputable def model (p : Plan) (c : Schedule) (A : Basis m n) (t : Fin m → ℚ)
    (x : Tapes n) (z : State) (Z : Program) (T : ℕ → ℕ) (w : ℕ) (v : Memory) : Core m n :=
  let L := (cvpBits A t).length
  let B := (replay A x n).basis
  { B := B
    t := t
    c := c
    Z := Z
    T := T
    inputLength := L
    change := (replay A x n).change
    transform := (v 245).toNat
    matrix := (v 221).toNat
    target := (v 222).toNat
    refs := references c B z.mem
    source := v
    floor := ColdCache.finish (z.mem 212).toNat m n
    top := p.ceiling c n L (z.mem 212).toNat m (coldPairs B c).length (hotPairs B c).length
      (copies c n)
    width := p.words n L + w
    growth := p.fees c n L }

theorem model_ledger (p : Plan) (full : LinearIndependent ℚ A.col)
    (ready : TrialTable.Ready c A t x us z) (Z : Program) (T : ℕ → ℕ) (w : ℕ) (v : Memory) :
    Ledger p (cvpBits A t).length (model p c A t x z Z T w v) z.mem :=
  from_table (r := model p c A t x z Z T w v) p full ready (references_match ..)

/-- Both axes are filters of the very same finite grid. -/
theorem fraction_widths (full : LinearIndependent ℚ A.col) (t : Fin m → ℚ) (x : Tapes n)
    (c : Schedule) :
    ∀ q ∈ coldPairs (replay A x n).basis c ++ hotPairs (replay A x n).basis c,
      q.1.size ≤ FilterWidths.width n (cvpBits A t).length ∧
      q.2.size ≤ FilterWidths.width n (cvpBits A t).length := by
  intro q hq
  have mem : q ∈ FilterWidths.grid A x := by
    rcases List.mem_append.mp hq with h | h <;> exact (List.mem_filter.mp h).1
  have le := (GridFilter.field_le (FilterWidths.top A t x) mem).trans
    (FilterWidths.grid_bound full t x).2
  simp only [WindowStep.inputBits,max_le_iff,GridFilter.fraction,Setup.bits_nat] at le
  exact le.2.2

/-- The transport and the two array bases are above the private guest
header, including on empty axes. -/
structure Original (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (z : State) : Prop where
  transform : 265 ≤ (z.mem 245).toNat
  change : TurnWinner.ChangeAt (cvpBits A t).length (z.mem 212).toNat (z.mem 245).toNat
    (replay A x n).change z.mem
  first : 265 ≤ (z.mem 131).toNat
  last : GridSwitch.next (replay A x n).basis c (z.mem 131).toNat ≤ (z.mem 212).toNat

theorem original (ready : TrialTable.Ready c A t x us z) : Original c A t x z := by
  obtain ⟨s,entry,_,base,fr,_⟩ := ready.previous
  obtain ⟨g,j,src,input,_⟩ := ColdCache.entry entry
  have here : (s.mem 212).toNat = ColdCache.frontier c A x j := by
    rw [input.cursor,Int.toNat_natCast]
  rw [here] at fr
  have keep := TurnTable.preserved ((by decide : 258 ≤ 265).trans input.high) fr
  have prev := src.header
  have flags := prev.flags
  have ⟨lo,_,_⟩ := ColdCache.grid_high flags.lay x
  have dst := lo.trans ((Nat.le_add_right ..).trans flags.lay.matrix)
  have free : g.free ≤ j := prev.old.trans ((Nat.le_add_right ..).trans prev.room)
  obtain ⟨lower,mid,upper⟩ := ColdCache.order c A x j
  have before := free.trans (lower.trans (mid.trans upper))
  have le : ColdCache.frontier c A x j ≤ (z.mem 212).toNat := by
    rw [← here,← base,ready.image.out.base,ready.image.out.next,
      Int.toNat_natCast,Int.toNat_natCast]
    exact Nat.le_add_right ..
  have change : TurnWinner.ChangeAt (cvpBits A t).length g.free g.change
      (replay A x n).change s.mem :=
    ⟨flags.lay.changeHigh,flags.lay.transformation,flags.bank.rank,flags.bank.length,
      flags.bank.change,flags.coeff⟩
  have ptr : (z.mem 245).toNat = g.change := by
    rw [keep.saved 245 (by decide),flags.bank.change,Int.toNat_natCast]
  refine ⟨by rw [ptr]; exact dst,?_,?_,?_⟩
  · rw [ptr]
    exact change.keep (before.trans le) (fun _ _ _ => keep.saved _ (by omega))
      (fun _ _ lt => keep.earlier _ (by omega) (lt.trans_le before))
  · rw [keep.saved 131 (by decide),src.lists.coldBase,Int.toNat_natCast]
    exact src.high.trans (lower.trans mid)
  · rw [ready.image.out.next,Int.toNat_natCast]
    exact Nat.le_add_right ..

/-- At header return read the transport address from the new state.
Only the still-live high prefix is used to recover the change matrix. -/
theorem Original.after (orig : Original c A t x z)
    (out : ColdCache.Output a b (z.mem 212).toNat (replay A x n).basis t z.mem s.mem)
    (e : Header P w s y) :
    let f := ColdCache.finish (z.mem 212).toNat m n
    265 ≤ (y.mem 245).toNat ∧ TurnWinner.ChangeAt (cvpBits A t).length f
      (y.mem 245).toNat (replay A x n).change y.mem := by
  intro f
  have old (i : ℕ) (l : 240 ≤ i) (k : i ≤ 245) : y.mem i = z.mem i :=
    (e.same _ (by omega) (by omega)).trans (out.low _ (by unfold ColdCache.held; omega))
  have hi : (z.mem 212).toNat ≤ f := by unfold f; rw [ColdCache.finish_eq]; omega
  rw [old 245 (by decide) le_rfl]
  exact ⟨orig.transform,orig.change.keep hi old
    (fun _ lo lt => (e.same _ (by omega) (by omega)).trans (out.high _ (by omega) lt))⟩

#print axioms Plan.words
#print axioms Rates.words
#print axioms model_ledger
#print axioms fraction_widths
#print axioms original
#print axioms Original.after

end CVPRelease.RoundArena
