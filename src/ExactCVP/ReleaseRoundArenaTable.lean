import ExactCVP.ReleaseRoundArenaPlan

/-!
# The table frontier and the exact high endpoint

The update below changes only the allocation fields of a RoundImage.Core.
It leaves the score width, data, source memory and program parameters to
the controller. Its top can be computed from the counts without constructing
the list of requests.
-/
namespace CVPRelease.RoundArena

open RoundImage (Core Tables)
open CVP.Parameters (Cost Schedule HasRate Fits cold hot)
open LinftySVP.Algorithm (State Memory bits)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open TrialTable (coldPairs hotPairs copies total)
open TrialAggregate (lowCount highCount)

variable {m n L f : ℕ} {p : Plan} {r : Core m n} {A : Basis m n}
    {t : Fin m → ℚ} {x : Tapes n} {us : List (Coeff n)} {z : State}

/-- The only facts an individual visit needs from the entire schedule. -/
structure Allocated (p : Plan) (L : ℕ) (r : Core m n) : Prop where
  rows : m ≤ L
  fees : r.growth = p.fees r.c n L
  bits : r.top.size ≤ p.width r.c n L

/-- Match the actual arrays. Repetitions are indexed by occurrence,
so equal numerator and denominator pairs may appear more than once. -/
structure Matches (a : Tables) (c : Schedule) (B : Basis m n) (u : Memory) : Prop where
  left : a.X = (u 131).toNat
  right : a.Y = GridSwitch.upperBase B c (u 131).toNat
  xs : a.xs = coldPairs B c
  ys : a.ys = hotPairs B c
  copies : a.N = TrialTable.copies c n

/-- The table occupies all three words of every descriptor before the
first cold-cache cell. The cache is outside the fold bill. -/
structure Ledger (p : Plan) (L : ℕ) (r : Core m n) (u : Memory) : Prop
    extends Allocated p L r where
  read : TurnTable.read u = r.script
  length : (u 151).toNat = r.script.length
  count : r.script.length = r.refs.xs.length + 1 + r.refs.xs.length*r.refs.ys.length*r.refs.N
  once : (r.script.map TurnTable.Request.kind).count 0 = 1
  cap : r.script.length ≤ TrialTable.capacity r.c n L
  tableEnd : (u 150).toNat + 3*r.script.length = (u 212).toNat
  cache : r.floor = ColdCache.finish (u 212).toNat m n
  floorSize : r.floor.size ≤ floorBits r.c n L
  sum : r.charge r.script =
    TrialFold.bill r.growth r.refs.xs.length r.refs.ys.length r.refs.N
  growth : r.charge r.script ≤ p.growth r.c n L
  endpoint : r.top = r.floor + r.charge r.script

/-- Numerical endpoint from counts alone. -/
def Plan.ceiling (p : Plan) (c : Schedule) (n L f m a b N : ℕ) :=
  ColdCache.finish f m n + TrialFold.bill (p.fees c n L) a b N

/-- Assign space to the actual controller. The argument f is the value
of word 212 at the *table* exit, before the cold cache. -/
def Plan.install (p : Plan) (L f : ℕ) (r : Core m n) : Core m n :=
  { r with
    floor := ColdCache.finish f m n
    growth := p.fees r.c n L
    top := p.ceiling r.c n L f m r.refs.xs.length r.refs.ys.length r.refs.N }

theorem charge_eq (r : Core m n) (endFee : r.growth.done = 0) :
    r.charge r.script = TrialFold.bill r.growth r.refs.xs.length r.refs.ys.length r.refs.N := by
  have eq := TrialFold.prices r.growth r.refs.X r.refs.xs.length r.refs.Y r.refs.ys.length r.refs.N
  rw [endFee, Nat.add_zero] at eq
  exact eq

theorem installed_top (p : Plan) (L f : ℕ) (r : Core m n) :
    let a := p.install L f r
    a.top = a.floor + a.charge a.script := by
  intro a
  rw [charge_eq a (by rfl)]
  rfl

theorem Matches.result {u : Memory} {a : Tables} {c : Schedule}
    (h : Matches a c A u) (img : TrialTable.Image A c (u 131).toNat u) :
    TurnTable.Result a.X a.xs.length a.Y a.ys.length a.N (GridSwitch.next A c (u 131).toNat) u := by
  rw [h.left,h.right,h.xs,h.ys,h.copies]
  exact img.out

theorem Matches.lengths {u : Memory} {a : Tables} {c : Schedule} (h : Matches a c A u) :
    a.xs.length = lowCount A c ∧ a.ys.length = highCount A c := by
  rw [h.xs,h.ys]
  exact TrialTable.lengths A c

theorem Matches.bill {u : Memory} (h : Matches r.refs r.c A u)
    (g : InputBounds.GridBounds A L) (fees : r.growth = p.fees r.c n L) :
    TrialFold.bill r.growth r.refs.xs.length r.refs.ys.length r.refs.N ≤ p.growth r.c n L := by
  rw [fees,h.lengths.1,h.lengths.2,h.copies]
  exact TrialAggregate.grid_bill g (p.tariff r.c) r.c

/-- General form for a core assembled independently of Plan.install. -/
theorem ledger (full : LinearIndependent ℚ A.col) (ready : TrialTable.Ready r.c A t x us z)
    (matchTable : Matches r.refs r.c (replay A x n).basis z.mem)
    (fees : r.growth = p.fees r.c n (cvpBits A t).length)
    (cache : r.floor = ColdCache.finish (z.mem 212).toNat m n)
    (top : r.top = r.floor + r.charge r.script) :
    Ledger p (cvpBits A t).length r z.mem := by
  have tab := matchTable.result ready.image
  have read : TurnTable.read z.mem = r.script := tab.read_eq
  have count : r.script.length = TurnTable.count r.refs.xs.length r.refs.ys.length r.refs.N :=
    TurnTable.requests_length ..
  have len : (z.mem 151).toNat = r.script.length := by
    rw [tab.length, Int.toNat_natCast, count]
  have cap : r.script.length ≤ TrialTable.capacity r.c n (cvpBits A t).length := by
    rw [← read, ready.image.counts.2.2.1]
    exact TrialTable.total_le full t x r.c
  have ordered : (z.mem 150).toNat + 3*r.script.length = (z.mem 212).toNat := by
    rw [tab.base,tab.next,Int.toNat_natCast,Int.toNat_natCast,count]
  have input := InputBounds.input full t
  have floorSize : r.floor.size ≤ floorBits r.c n (cvpBits A t).length := by
    rw [cache]
    exact floor_bound input.rows ready.bound
  have sum := charge_eq r (by rw [fees]; rfl)
  have growth := sum.le.trans (matchTable.bill (input.beforeTables (input.state x n)).grid fees)
  have bits := endpoint_bound floorSize growth
  rw [← top] at bits
  exact ⟨⟨input.rows,fees,bits⟩,read,len,count,by rw [← read]; exact tab.one_fallback,
    cap,ordered,cache,floorSize,sum,growth,top⟩

/-- A single post-table state suffices, for any greedy tapes. -/
theorem from_table (p : Plan) (full : LinearIndependent ℚ A.col)
    (ready : TrialTable.Ready r.c A t x us z)
    (matchTable : Matches r.refs r.c (replay A x n).basis z.mem) :
    Ledger p (cvpBits A t).length (p.install (cvpBits A t).length (z.mem 212).toNat r) z.mem :=
  ledger full ready matchTable rfl rfl (installed_top ..)

namespace Ledger
variable {u : Memory} (h : Ledger p L r u)
include h

theorem frontier : (u 212).toNat ≤ r.floor := by
  rw [h.cache, ColdCache.finish_eq]
  omega

theorem count_le : r.script.length ≤ r.floor := by
  have := h.frontier
  have := h.tableEnd
  omega

theorem endpoint_size : (r.floor + r.charge r.script).size ≤ p.width r.c n L := by
  rw [← h.endpoint]
  exact h.bits

theorem address {i : ℕ} (hi : i ≤ r.floor + r.charge r.script) :
    i.size ≤ p.width r.c n L :=
  (Nat.size_le_size hi).trans h.endpoint_size

theorem descriptors :
    (TurnTable.read u).length ≤ TrialTable.capacity r.c n L ∧
    (TurnTable.read u).length.size ≤ p.width r.c n L ∧
    (u 151).toNat.size ≤ p.width r.c n L ∧
    (u 212).toNat.size ≤ p.width r.c n L ∧
    ∀ i ≤ r.script.length, (u 150).toNat + 3*i ≤ r.floor ∧
      ((u 150).toNat + 3*i).size ≤ p.width r.c n L := by
  rw [h.read,h.length]
  have fr := h.frontier
  have count := h.address (h.count_le.trans (Nat.le_add_right ..))
  refine ⟨h.cap,count,count,h.address (fr.trans (Nat.le_add_right ..)),?_⟩
  intro i hi
  have := h.tableEnd
  exact ⟨by omega,h.address (by omega)⟩

theorem chronological :
    ((TurnTable.read u).map (TrialFold.fee r.growth)).sum = r.charge r.script ∧
    r.charge r.script = r.refs.xs.length * p.direct n L +
      (n + r.refs.xs.length * (r.refs.ys.length * (r.refs.N * p.paired r.c n L))) := by
  refine ⟨by rw [h.read]; rfl, ?_⟩
  rw [h.sum, TrialFold.bill, h.fees]
  exact Nat.add_zero _

end Ledger

#print axioms Plan.ceiling
#print axioms Plan.install
#print axioms installed_top
#print axioms ledger
#print axioms from_table
#print axioms Ledger.descriptors
#print axioms Ledger.chronological

end CVPRelease.RoundArena
