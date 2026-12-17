import ExactCVP.ReleaseTreeAppendPublish

/-! # Entry bounds and the cost of a realized branch -/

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

def entryTime (J : Job d r D c) := Transfers.price save (bitCount J.k)
def exitTime (J : Job d r D c) (a : Args) := Transfers.price publish (publishWidth J a)

def fuel (J : Job d r D c) (a : Args) (h : ℕ) :=
  2 + (TreeEdge.ticks (inner J) a + (copyTicks (15*d+r) h + 7))

def ticks (J : Job d r D c) (a : Args) := fuel J a a.B

/-- Only h rows pass through the indirect copy loop. -/
def price (J : Job d r D c) (a : Args) (h : ℕ) :=
  entryTime J + TreeEdge.price (inner J) a h +
    copyUnit J a * copyTicks (15*d+r) h + exitTime J a

def fixed (J : Job d r D c) (a : Args) := 9 + entryTime J + exitTime J a

def rate (J : Job d r D c) (a : Args) :=
  TreeEdge.rate (inner J) a + fixed J a + (copyUnit J a + 1)*(8*(15*d+r)+13)

def budget (J : Job d r D c) (a : Args) := (J.k+a.B+1)*rate J a

/-- Additional high cells beyond the original J.dst. -/
def growth (J : Job d r D c) (a : Args) :=
  let n := 15*d+r
  J.k*n + TreeEdge.stride a.j*J.k + J.k + J.k +
    (a.j+1)*n + 2*J.k*(n+10) + a.B*(n+4)

def cellRate (n j : ℕ) :=
  (n+TreeEdge.stride j+2+2*(n+10)) + (j+1)*n + (n+4)

theorem ceiling_eq (J : Job d r D c) (a : Args) :
    TreeEdge.ceiling J a = J.dst + growth J a := by
  simp only [TreeEdge.ceiling,TreeEdge.peelBase,TreeEdge.pathBase,Job.stop,Job.ptr,
    growth,Nat.add_assoc]

theorem growth_le (J : Job d r D c) (a : Args) :
    growth J a ≤ (J.k+a.B+1)*cellRate (15*d+r) a.j := by
  let n := 15*d+r
  have split : growth J a =
      J.k*(n+TreeEdge.stride a.j+2+2*(n+10)) + (a.j+1)*n + a.B*(n+4) := by
    simp only [growth,n,Nat.mul_add,Nat.mul_comm (TreeEdge.stride a.j) J.k,
      Nat.mul_comm 2 J.k,Nat.mul_assoc]
    omega
  rw [split,cellRate,Nat.mul_add (J.k+a.B+1),Nat.mul_add (J.k+a.B+1) _ ((a.j+1)*(15*d+r))]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) (Nat.mul_le_mul_right _ (by omega))

variable {h h' n : ℕ}

theorem copy_formula (n h : ℕ) : copyTicks n h = 8*(h*n)+13 :=
  AppendRoots.ticks_eq _

theorem copy_mono (le : h ≤ h') : copyTicks n h ≤ copyTicks n h' := by
  rw [copy_formula,copy_formula]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le)) _

theorem price_mono (le : h ≤ h') : price J a h ≤ price J a h' :=
  Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_left (TreeEdge.price_mono le) _)
    (Nat.mul_le_mul_left _ (copy_mono le))) _

/-- The extra cost is a constant number of transfers plus the actual
collector ticks with their operand charges. -/
theorem actual (le : h ≤ a.B) :
    fuel J a h + price J a h ≤ TreeEdge.budget (inner J) a + fixed J a +
      (copyUnit J a + 1)*(8*(h*(15*d+r))+13) := by
  have bound := (Nat.add_le_add_left
    (TreeEdge.price_mono (J := inner J) (a := a) le) _).trans (TreeEdge.linear (inner J) a)
  rw [fuel,price,fixed,← copy_formula,Nat.add_mul,one_mul]
  omega

theorem linear (J : Job d r D c) (a : Args) :
    ticks J a + price J a a.B ≤ budget J a := by
  apply (actual (J := J) (a := a) le_rfl).trans
  rw [budget,rate,Nat.mul_add (J.k+a.B+1),Nat.mul_add (J.k+a.B+1) _ (fixed J a)]
  refine Nat.add_le_add (Nat.add_le_add le_rfl (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) ?_
  rw [Nat.mul_left_comm (J.k+a.B+1),← copy_formula]
  exact Nat.mul_le_mul_left _ ((AppendRoots.ticks_le ..).trans
    (Nat.mul_le_mul_right _ (by omega)))

/-- A path records exactly one save, one joint tree experiment and
the two deterministic calls on its particular output. -/
inductive Path (J : Job d r D c) (a : Args) (xs : List (Vec (15*d+r))) (left : ℕ)
    (P : Program) (s : State) : Exit (List (Vec (15*d+r))) → Prop where
  | done {v z : State} {y : Exit (TreeEdge.Sample (15*d+r))}
      (start : Saved J a P s v) (p : TreeEdge.Branch (inner J) a P v y)
      (last : Suffix J a xs left y.value.output P y.state z) :
      Path J a xs left P s ⟨y.value.output,z,
        2+(y.ticks+(copyTicks (15*d+r) y.value.output.length+7))⟩

variable {xs : List (Vec (15*d+r))} {left : ℕ} {x : Exit (List (Vec (15*d+r)))}

theorem Path.time (h : Path J a xs left P s x) (b : J.Layout) :
    x.state.time ≤ s.time + price J a x.value.length := by
  cases h with
  | @done v z y start p last =>
    obtain ⟨w,copy,post⟩ := last.steps
    have pay : v.time ≤ s.time + entryTime J := start.move.paid
    have edge := (p.account (inner_layout b)).time.trans (Nat.add_le_add_right pay _)
    have collectCost := copy.time.trans (Nat.add_le_add_right edge _)
    have final : z.time ≤ w.time + exitTime J a := post.move.paid
    exact (final.trans (Nat.add_le_add_right collectCost _)).trans_eq (by
      simp only [price,Nat.add_assoc])

#print axioms ticks
#print axioms price
#print axioms rate
#print axioms growth
#print axioms growth_le
#print axioms actual
#print axioms linear
#print axioms Path.time
end CVPRelease.TreeAppend
