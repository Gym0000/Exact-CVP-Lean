import ExactCVP.ReleaseTreeAppendPrefix

/-! # Degree bounds for the live per-row prices -/

namespace CVPRelease.TreeAppend

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open CVPRelease.Flow (Segment Exit)
open LeafBatch (Job Row Route)
open FlagImage (Stage)
open CVP.IntegerAveraging (Vec)
open TreeEdge (Args floorAddr)
open AppendRoots (cursor Controller)

variable {d r D c : ℕ} {J : Job d r D c} {a : Args} {P : Program} {s z : State}

open RouteKeysRAM.Table (bitCount)

def routeWidth (J : Job d r D c) (a : Args) :=
  bitCount J.stop + bitCount J.k + bitCount (J.pc+664) + TreeEdge.stride a.j + 3

def peelWidth (J : Job d r D c) (a : Args) :=
  PeelRAM.addressRate (bitCount (15*d+r)) (bitCount a.j) (bitCount J.k)
    (bitCount a.B) (bitCount (TreeEdge.peelBase J a)) (bitCount (J.pc+664))

def linkWidth (J : Job d r D c) (a : Args) :=
  ScalarBounds.bits (max (TreeEdge.win J a).hi (J.pc+576))

/-- The non-logarithmic inputs are the leaf radius, the row stride,
the depth and routing widths. Addresses and controller counts contribute
only through their binary widths. -/
def width (J : Job d r D c) (a : Args) :=
  let K := inner J
  K.R + (15*d+r) + a.j + TreeEdge.stride a.j + (Front.groupBits a.j+1) +
    linkWidth K a + routeWidth K a + peelWidth K a + J.W.width +
    bitCount J.k + bitCount a.prior + bitCount a.remaining + copyWidth J a +
    publishWidth J a + 100

variable {R n j x i g A : ℕ}

private theorem sq (hr : 100 ≤ R) : R ≤ R^2 := by
  simpa using Nat.pow_le_pow_right (show 0 < R by omega) (by decide : 1 ≤ 2)

private theorem mult {l k a b : ℕ} (u : l ≤ a*R) (v : k ≤ b*R) : l*k ≤ a*b*R^2 :=
  (Nat.mul_le_mul u v).trans_eq (by rw [Nat.mul_mul_mul_comm, pow_two])

private theorem peel_ticks {l : ℕ} (hr : 100 ≤ R) (hn : n ≤ R)
    (hj : j+2 ≤ R) (hl : l ≤ R) : PeelRAM.tickRate n j l ≤ 400*R^3 := by
  have t := sq hr
  have row : n*(12*n+28) ≤ 13*R^2 := by
    simpa using mult (show n ≤ 1*R by omega) (show 12*n+28 ≤ 13*R by omega)
  have both : (j+2)*n ≤ R^2 := (Nat.mul_le_mul hj hn).trans_eq (pow_two R).symm
  have bound : PeelRAM.rowRate n j l ≤ 400*R^2 := by
    unfold PeelRAM.rowRate LayerJoin.stepRate RouteKeysRAM.levelBound RouteKeysRAM.rowBound
    omega
  exact (Nat.mul_le_mul hj bound).trans_eq (by rw [Nat.mul_left_comm,← pow_succ'])

private theorem peel_time {l : ℕ} (hr : 100 ≤ R) (hn : n ≤ R)
    (hj : j+2 ≤ R) (hl : l ≤ R) (hx : x ≤ R) (hi : i ≤ R) (hg : g ≤ R) (ha : A ≤ R) :
    PeelRAM.timeRate n j x l i g A ≤ 41600*R^7 := by
  have t := sq hr
  have t' : R^2 ≤ R^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have both : (j+2)*n ≤ R^2 := (Nat.mul_le_mul hj hn).trans_eq (pow_two R).symm
  have operand : LayerJoin.operandBound n j x l i (g+1) A + 1 ≤ 10*R^2 := by
    unfold LayerJoin.operandBound RouteKeysRAM.payload
    omega
  have unit : PeelRAM.priceBound n j x l i g A ≤ 104*R^4 := by
    have pay := Nat.pow_le_pow_left operand 2
    rw [mul_pow,← pow_mul] at pay
    change _ ≤ 100*R^4 at pay
    change 1 + 3*A + (LayerJoin.operandBound n j x l i (g+1) A + 1)^2 ≤ _
    omega
  exact (Nat.mul_le_mul unit (peel_ticks hr hn hj hl)).trans_eq (by
    rw [Nat.mul_mul_mul_comm,← pow_add])

private theorem route_ticks (hr : 100 ≤ R) (hj : j+2 ≤ R) (hg : Front.groupBits j+1 ≤ R) :
    RouteBatch.tickRate j ≤ 40*R^2 := by
  have t := sq hr
  have m : (j+1)*(17*Front.groupBits j+21) ≤ 18*R^2 := by
    simpa using mult (show j+1 ≤ 1*R by omega) (show 17*Front.groupBits j+21 ≤ 18*R by omega)
  simp only [RouteBatch.tickRate]
  omega

private theorem route_time (hr : 100 ≤ R) (hj : j+2 ≤ R) (hg : Front.groupBits j+1 ≤ R)
    (hl : TreeEdge.stride j ≤ R) (ha : A ≤ R) :
    RouteBatch.timeRate j A ≤ 600*R^4 := by
  have t := sq hr
  have pay := Nat.pow_le_pow_left (show TreeEdge.stride j+A+3 ≤ 3*R by omega) 2
  rw [mul_pow] at pay
  have unit : RouteTape.unitPrice (Front.groupBits j) j A ≤ 15*R^2 := by
    change 1 + 3*A + (TreeEdge.stride j + A + 3)^2 ≤ _
    omega
  exact (Nat.mul_le_mul unit (route_ticks hr hj hg)).trans_eq (by
    rw [Nat.mul_mul_mul_comm,← pow_add])

private theorem link_price (hr : 100 ≤ R) (ha : linkWidth J a ≤ R) :
    TreeEdge.linkTime J a ≤ 100*R^2 := by
  have t := sq hr
  have pay := Nat.pow_le_pow_left (show 0+linkWidth J a+2+1 ≤ 2*R by omega) 2
  rw [mul_pow] at pay
  change (1+3*linkWidth J a+(0+linkWidth J a+2+1)^2)*11 ≤ _
  omega

private theorem fixed_price (hr : 100 ≤ R) (hi : bitCount J.k ≤ R)
    (hp : publishWidth J a ≤ R) : fixed J a ≤ 100*R^2 := by
  have t := sq hr
  have load := Nat.pow_le_pow_left (show bitCount J.k+12 ≤ 2*R by omega) 2
  have store := Nat.pow_le_pow_left (show publishWidth J a+12 ≤ 2*R by omega) 2
  rw [mul_pow] at load store
  change 9+(28+(bitCount J.k+12)^2)*2+(28+(publishWidth J a+12)^2)*7 ≤ _
  omega

private theorem copy_price (hr : 100 ≤ R) (hn : 15*d+r ≤ R)
    (hx : J.W.width ≤ R) (ho : bitCount a.prior ≤ R) (hi : bitCount a.remaining ≤ R)
    (ha : copyWidth J a ≤ R) : (copyUnit J a + 1)*(8*(15*d+r)+13) ≤ 400*R^3 := by
  have t := sq hr
  have pay := Nat.pow_le_pow_left (show J.W.width + bitCount a.prior + bitCount a.remaining +
    copyWidth J a + 3 ≤ 5*R by omega) 2
  rw [mul_pow] at pay
  have unit : copyUnit J a + 1 ≤ 40*R^2 := by
    change 1+3*copyWidth J a + (J.W.width + bitCount a.prior + bitCount a.remaining +
      copyWidth J a + 3)^2 + 1 ≤ _
    omega
  exact (Nat.mul_le_mul unit (show 8*(15*d+r)+13 ≤ 10*R by omega)).trans_eq (by
    rw [Nat.mul_mul_mul_comm,← pow_succ])

def factor := LeafBatch.tickFactor + LeafBatch.timeFactor + 100000

/-- A single degree, independent of all machine inputs and addresses. -/
theorem polynomial (J : Job d r D c) (a : Args) :
    rate J a ≤ factor * width J a ^ 21 := by
  let K := inner J
  let R := width J a
  have fields : 100 ≤ R ∧ K.R ≤ R ∧ 15*d+r ≤ R ∧ a.j+2 ≤ R ∧ TreeEdge.stride a.j ≤ R ∧
      Front.groupBits a.j+1 ≤ R ∧ linkWidth K a ≤ R ∧ routeWidth K a ≤ R ∧ peelWidth K a ≤ R ∧
      J.W.width ≤ R ∧ bitCount J.k ≤ R ∧ bitCount a.prior ≤ R ∧ bitCount a.remaining ≤ R ∧
      copyWidth J a ≤ R ∧ publishWidth J a ≤ R := by
    simp only [R,width,K]
    omega
  obtain ⟨hr,leaf,hn,hj,hl,hg,link,route,peel,hx,hi,ho,hrem,ha,hp⟩ := fields
  have pos : 0 < R := by omega
  have move {i : ℕ} (h : i ≤ 21) := Nat.pow_le_pow_right pos h
  have small : 11 + (RouteBatch.tickRate a.j +
      PeelRAM.tickRate (15*d+r) a.j (TreeEdge.stride a.j)) + TreeEdge.linkTime K a +
      TreeEdge.routePrice K a + TreeEdge.peelPrice K a + fixed J a +
      (copyUnit J a+1)*(8*(15*d+r)+13) ≤ 100000*R^21 := by
    have rt := route_ticks hr hj hg
    have pt := peel_ticks hr hn hj hl
    have lt := link_price hr link
    have rp : TreeEdge.routePrice K a ≤ 600*R^4 := route_time hr hj hg hl route
    have pp : TreeEdge.peelPrice K a ≤ 41600*R^7 := peel_time hr hn hj hl hx hi hg peel
    have ft := fixed_price hr hi hp
    have cp := copy_price hr hn hx ho hrem ha
    have := move (by decide : 2 ≤ 21)
    have := move (by decide : 3 ≤ 21)
    have := move (by decide : 4 ≤ 21)
    have := move (by decide : 7 ≤ 21)
    have := sq hr
    omega
  have step := Nat.mul_le_mul_left LeafBatch.tickFactor
    ((Nat.pow_le_pow_left leaf 5).trans (move (by decide)))
  have time := Nat.mul_le_mul_left LeafBatch.timeFactor (Nat.pow_le_pow_left leaf 21)
  refine le_trans ?_ ((Nat.add_le_add (Nat.add_le_add step time) small).trans_eq ?_)
  · change LeafBatch.tickFactor * K.R^5 + (11 + (RouteBatch.tickRate a.j +
      PeelRAM.tickRate (15*d+r) a.j (TreeEdge.stride a.j))) +
      (LeafBatch.timeFactor * K.R^21 + TreeEdge.linkTime K a +
      TreeEdge.routePrice K a + TreeEdge.peelPrice K a) + fixed J a +
      (copyUnit J a+1)*(8*(15*d+r)+13) ≤ _
    omega
  · exact (congrArg (· + 100000*R^21)
      (Nat.add_mul LeafBatch.tickFactor LeafBatch.timeFactor (R^21)).symm).trans
      (Nat.add_mul _ _ _).symm

#print axioms width
#print axioms factor
#print axioms polynomial
end CVPRelease.TreeAppend
