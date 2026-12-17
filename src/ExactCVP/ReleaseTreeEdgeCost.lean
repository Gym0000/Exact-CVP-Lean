import ExactCVP.ReleaseTreeEdgeOnline

/-! # Costs known on entry

The address charges use binary lengths. Only the outer factors use the
numerical batch count and quota. The time bound can also use the actual
number emitted at the root.
-/

namespace CVPRelease.TreeEdge

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPRelease.Flow (Segment Exit)
open LeafBatch (Job Row Route)
open FlagImage (Stage)
open CVP.IntegerAveraging (Vec)

variable {d r D c : ℕ} {J : Job d r D c} {P : Program} {s z : State}

open RouteKeysRAM.Table (bitCount)
variable {a : Args} {xs : List (Row (15*d+r))} {m v : Memory}
variable {x : Exit (List (Row (15*d+r)))} {μ : PMF (Exit (List (Row (15*d+r))))}

def stride (j : ℕ) := (j+1)*(Front.groupBits j+1)
def pathBase (J : Job d r D c) (a : Args) := J.stop + stride a.j * J.k
def peelBase (J : Job d r D c) (a : Args) := pathBase J a + J.k + J.k

def routePrice (J : Job d r D c) (a : Args) :=
  RouteBatch.timeRate a.j
    (bitCount J.stop + bitCount J.k + bitCount (J.pc+664) + stride a.j + 3)

def peelPrice (J : Job d r D c) (a : Args) :=
  let A := PeelRAM.addressRate (bitCount (15*d+r)) (bitCount a.j) (bitCount J.k)
    (bitCount a.B) (bitCount (peelBase J a)) (bitCount (J.pc+664))
  PeelRAM.timeRate (15*d+r) a.j J.W.width (stride a.j) (bitCount J.k) (Front.groupBits a.j+1) A

def routeTicks (J : Job d r D c) (a : Args) :=
  (J.k+1)*RouteBatch.tickRate a.j + (J.k+a.B+1)*PeelRAM.tickRate (15*d+r) a.j (stride a.j)

def ticks (J : Job d r D c) (a : Args) := J.ticks + (11 + routeTicks J a)

def price (J : Job d r D c) (a : Args) (v : ℕ) :=
  J.time + linkTime J a + (J.k+1)*routePrice J a + (J.k+v+1)*peelPrice J a

def rate (J : Job d r D c) (a : Args) :=
  LeafBatch.tickFactor * Nat.pow J.R 5 + (11 + (RouteBatch.tickRate a.j +
    PeelRAM.tickRate (15*d+r) a.j (stride a.j))) +
  (LeafBatch.timeFactor * Nat.pow J.R 21 + linkTime J a + routePrice J a + peelPrice J a)

def budget (J : Job d r D c) (a : Args) := (J.k+a.B+1)*rate J a

theorem pathBase_eq (len : xs.length = J.k) :
    (batch J a xs).paths = pathBase J a := by
  rw [RouteBatch.Batch.paths,RouteBatch.Batch.len,RouteBatch.Batch.stride_eq]
  change J.stop + stride a.j * xs.length = _
  rw [len]; rfl

theorem peelBase_eq (len : xs.length = J.k) :
    (batch J a xs).free = peelBase J a := by
  rw [RouteBatch.Batch.free,RouteBatch.Batch.marks,pathBase_eq len]
  change pathBase J a + xs.length + xs.length = _
  rw [len]; rfl

theorem route_bound (len : xs.length = J.k) :
    (batch J a xs).onlineTicks ≤ routeTicks J a ∧
    RouteBatch.timeBound (batch J a xs) (J.pc+664) = (J.k+1)*routePrice J a := by
  have u : (batch J a xs).u = J.k := len
  constructor
  · refine (Nat.add_le_add_right (RouteBatch.ticks_le (batch J a xs)) _).trans_eq ?_
    rw [RouteBatch.Batch.peelTicks,RouteBatch.Batch.stride_eq,u]
    rfl
  · rw [RouteBatch.timeBound,RouteBatch.address,RouteBatch.Batch.stride_eq,u]
    rfl

/-- Width of the actual table, including signed, repeated or empty rows. -/
theorem coeff_le (data : LeafBatch.Stored J 0 xs m) :
    (batch J a xs).coeffBits ≤ J.W.width := by
  let b := batch J a xs
  let t : b.Tape := fun _ => false
  apply (b.source t).table.coeffBits_le
  intro i k
  apply data.small
  exact List.mem_flatMap.mpr ⟨xs.get i,List.get_mem ..,List.mem_ofFn.mpr ⟨k,rfl⟩⟩

theorem peel_bound (len : xs.length = J.k) (data : LeafBatch.Stored J 0 xs m) :
    (batch J a xs).peelRate (J.pc+576) ≤ peelPrice J a := by
  have u : (batch J a xs).u = J.k := len
  rw [RouteBatch.Batch.peelRate,RouteBatch.Batch.peelAddress,RouteBatch.Batch.stride_eq,
    peelBase_eq len,u]
  exact (PeelRAM.rate_upper (coeff_le (a := a) data) le_rfl).2

theorem price_mono {u v : ℕ} (h : u ≤ v) : price J a u ≤ price J a v :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add_left h _) _)) _

theorem linear (J : Job d r D c) (a : Args) :
    ticks J a + price J a a.B ≤ budget J a := by
  obtain ⟨t,p,ht,hp⟩ := J.polynomial
  have count : J.k+1 ≤ J.k+a.B+1 := by omega
  have fixed (k : ℕ) : k ≤ (J.k+a.B+1)*k := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have move (k : ℕ) := Nat.mul_le_mul_right k count
  rw [budget,rate,Nat.mul_add,Nat.mul_add (J.k+a.B+1) (LeafBatch.tickFactor * _),
    Nat.mul_add (J.k+a.B+1) 11,Nat.mul_add (J.k+a.B+1) (RouteBatch.tickRate _),
    Nat.mul_add (J.k+a.B+1) _ (peelPrice _ _),Nat.mul_add (J.k+a.B+1) _ (routePrice _ _),
    Nat.mul_add (J.k+a.B+1) _ (linkTime _ _)]
  exact Nat.add_le_add
    (Nat.add_le_add (t.trans (ht.trans (move _)))
      (Nat.add_le_add (fixed 11) (Nat.add_le_add (move _) le_rfl)))
    (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (p.trans (hp.trans (move _))) (fixed _)) (move _)) le_rfl)

#print axioms stride
#print axioms pathBase
#print axioms peelBase
#print axioms routePrice
#print axioms peelPrice
#print axioms ticks
#print axioms price
#print axioms budget
#print axioms route_bound
#print axioms coeff_le
#print axioms peel_bound
#print axioms linear

end CVPRelease.TreeEdge
