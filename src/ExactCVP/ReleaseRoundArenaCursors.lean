import ExactCVP.ReleaseRoundArenaTable

/-!
# Local allocation at every visit

The right endpoint of each interval is an allowed free cursor. A store
uses an address strictly below that endpoint. At every cursor the bill
for the unvisited tail still fits, even when a list uses its full grant.
-/
namespace CVPRelease.RoundArena

open RoundImage (Core Begin Loop)
open TurnTable (Request)
open Spec (Coeff)
open LinftySVP.Algorithm (Memory State bits)

variable {m n L F d inc i j k a b g h : ℕ} {p : Plan} {r : Core m n}
    {rs : List Request} {x : Option (Coeff n)} {s : State} {u : Memory}

/-- The two inequalities to be supplied at an actual list return.
No restriction is placed on the data or on the history leading to it. -/
def Advances (start increment free : ℕ) : Prop :=
  start ≤ free ∧ free ≤ start + increment

/-- Both the local grant and the global suffix invariant, for an entire
closed interval of cursors. -/
structure Interval (p : Plan) (L : ℕ) (r : Core m n) (rs : List Request)
    (F inc lo hi : ℕ) : Prop where
  high : 265 ≤ F
  floor : r.floor ≤ F
  start : F ≤ lo
  order : lo ≤ hi
  stop : hi ≤ F + inc
  remaining : hi + r.charge rs ≤ r.top
  bits : hi.size ≤ p.width r.c n L

abbrev Inside (p : Plan) (L : ℕ) (r : Core m n) (rs : List Request) (F inc i : ℕ) :=
  Interval p L r rs F inc i i

namespace Interval
variable (w : Interval p L r rs F inc a b)
include w

theorem sub (lo : a ≤ i) (ord : i ≤ j) (hi : j ≤ b) :
    Interval p L r rs F inc i j :=
  ⟨w.high,w.floor,w.start.trans lo,ord,hi.trans w.stop,
    (Nat.add_le_add_right hi _).trans w.remaining,(Nat.size_le_size hi).trans w.bits⟩

theorem point (lo : a ≤ i) (hi : i ≤ b) : Inside p L r rs F inc i :=
  w.sub lo le_rfl hi

theorem left : Inside p L r rs F inc a := w.point le_rfl w.order
theorem right : Inside p L r rs F inc b := w.point w.order le_rfl

theorem reached {t : ℕ} (eq : b = a + t) (move : Advances a t i) :
    Inside p L r rs F inc i :=
  w.point move.1 (move.2.trans_eq eq.symm)

theorem address (le : i ≤ b) : i.size ≤ p.width r.c n L :=
  (Nat.size_le_size le).trans w.bits

/-- The width belongs to this particular published value. -/
theorem port (eq : u k = (b : ℤ)) :
    (u k).toNat = b ∧ LinftySVP.Algorithm.bits (u k) ≤ p.width r.c n L := by
  rw [eq, Int.toNat_natCast, Setup.bits_nat]
  exact ⟨rfl,w.bits⟩

end Interval

/-- Only the selected Begin and the precomputed allocation are used.
In particular x can be any incumbent, including none. -/
theorem Allocated.visit (a : Allocated p L r) (e : Begin r rs d F inc x s) :
    Interval p L r rs F inc F (F+inc) := by
  have hi := e.tail.high
  have last := e.tail.endAt
  have floor := e.floor
  exact ⟨by omega,e.floor,le_rfl,Nat.le_add_right ..,le_rfl,e.capacity,
    (Nat.size_le_size (Nat.le_of_add_right_le e.capacity)).trans a.bits⟩

theorem Allocated.ports (a : Allocated p L r) (e : Begin r rs d F inc x s) :
    LinftySVP.Algorithm.bits (s.mem 212) ≤ p.width r.c n L ∧ LinftySVP.Algorithm.bits (s.mem 150) ≤ p.width r.c n L ∧
    LinftySVP.Algorithm.bits (s.mem 151) ≤ p.width r.c n L ∧
    (F+inc+r.charge rs).size ≤ p.width r.c n L := by
  have cur := (a.visit e).left
  have endAt := e.tail.endAt
  have floor := e.floor
  rw [e.tail.table.base,e.tail.table.length,Setup.bits_nat,Setup.bits_nat]
  exact ⟨(cur.port e.ptr).2,cur.address (by omega),cur.address (by omega),
    (Nat.size_le_size e.capacity).trans a.bits⟩

abbrev Direct (p : Plan) (L : ℕ) (r : Core m n) (rs : List Request) (F lo hi : ℕ) :=
  Interval p L r rs F r.growth.direct lo hi

abbrev Paired (p : Plan) (L : ℕ) (r : Core m n) (rs : List Request) (F lo hi : ℕ) :=
  Interval p L r rs F r.growth.trial lo hi

structure Cold (p : Plan) (L : ℕ) (r : Core m n) (rs : List Request) (F : ℕ) : Prop where
  push : Direct p L r rs F F (F+38)
  call : Direct p L r rs F (F+38) (F+38+p.cold n L)

theorem Allocated.direct (a : Allocated p L r) (e : Begin r rs d F r.growth.direct x s) :
    Cold p L r rs F := by
  have w := a.visit e
  have fee : r.growth.direct = 38 + p.cold n L := by rw [a.fees]; rfl
  exact ⟨w.sub le_rfl (by omega) (by omega),w.sub (by omega) (by omega) (by omega)⟩

theorem Cold.reached (a : Cold p L r rs F) (move : Advances (F+38) (p.cold n L) g) :
    Inside p L r rs F r.growth.direct g :=
  a.call.reached rfl move

/-- The first inner frame starts at the precise cursor returned by setup. -/
def prepared (F m n : ℕ) := HotSetup.cursor true (F+38) m n

/-- The first slot saves the parent, the next seventeen hold caller words. -/
def firstBase (F m n : ℕ) := prepared F m n + 18

/-- This push starts where the first call actually stopped. -/
def secondBase (g : ℕ) := g + 8

theorem prepared_eq (F m n : ℕ) : prepared F m n = F+38+setup n m :=
  cursor_eq ..

/-- The final interval still has all four guard cells available. -/
structure Final (p : Plan) (L : ℕ) (r : Core m n) (rs : List Request) (F h : ℕ) : Prop where
  area : Paired p L r rs F h (h + guard + OrientRate.G r.c p.B n L)

/-- At this point only the first return address is known. -/
structure Second (p : Plan) (L : ℕ) (r : Core m n) (rs : List Request) (F g : ℕ) : Prop where
  reached : Inside p L r rs F r.growth.trial g
  push : Paired p L r rs F g (secondBase g)
  call : Paired p L r rs F (secondBase g) (secondBase g + p.hot n L)
  finish : ∀ h, Advances (secondBase g) (p.hot n L) h → Final p L r rs F h

/-- No value from either list is needed to bound the setup or the first call. -/
structure Warm (p : Plan) (L : ℕ) (r : Core m n) (rs : List Request) (F : ℕ) : Prop where
  outer : Paired p L r rs F F (F+38)
  setup : Paired p L r rs F (F+38) (prepared F m n)
  push : Paired p L r rs F (prepared F m n) (firstBase F m n)
  call : Paired p L r rs F (firstBase F m n) (firstBase F m n + p.hot n L)
  second : ∀ g, Advances (firstBase F m n) (p.hot n L) g → Second p L r rs F g

/-- The exact worst-case cursor with the actual row dimension. -/
theorem Allocated.warm_stop (a : Allocated p L r) (F : ℕ) :
    secondBase (firstBase F m n + p.hot n L) + p.hot n L + guard + OrientRate.G r.c p.B n L ≤
      F + r.growth.trial := by
  have fee : r.growth.trial =
      38 + setup n L + 18 + p.hot n L + 8 + p.hot n L + guard + OrientRate.G r.c p.B n L := by
    rw [a.fees]; rfl
  have := setup_le (n := n) a.rows
  rw [secondBase,firstBase,prepared_eq,fee]
  omega

theorem Allocated.paired (a : Allocated p L r) (e : Begin r rs d F r.growth.trial x s) :
    Warm p L r rs F := by
  have w := a.visit e
  have last := a.warm_stop F
  have prep := prepared_eq F m n
  have first : firstBase F m n = prepared F m n + 18 := rfl
  rw [secondBase] at last
  refine ⟨w.sub le_rfl (by omega) (by omega),w.sub (by omega) (by omega) (by omega),
    w.sub (by omega) (by omega) (by omega),w.sub (by omega) (by omega) (by omega),?_⟩
  rintro g ⟨lo,hi⟩
  have next : secondBase g = g + 8 := rfl
  refine ⟨w.point (by omega) (by omega),w.sub (by omega) (by omega) (by omega),
    w.sub (by omega) (by omega) (by omega),?_⟩
  rintro h ⟨low,high⟩
  exact ⟨w.sub (by omega) (by omega) (by omega)⟩

theorem Final.reached (a : Final p L r rs F h) : Inside p L r rs F r.growth.trial h :=
  a.area.left

theorem Final.guarded (a : Final p L r rs F h) : Paired p L r rs F h (h+4) :=
  a.area.sub le_rfl (Nat.le_add_right ..) (Nat.le_add_right ..)

/-- The fallback never enters a list body. It simply appends one row. -/
theorem Allocated.fallback (a : Allocated p L r) {pc : ℕ}
    (loop : Loop r pc (TurnTable.fallback :: rs) x s d F) :
    Interval p L r rs F r.growth.fallback F (F+n) := by
  have charge : F + r.growth.fallback + r.charge rs ≤ r.top := RoundImage.booked loop
  have fee : r.growth.fallback = n := by rw [a.fees]; rfl
  have top := loop.endAt
  have low := loop.low
  have high := loop.high
  rw [fee] at charge ⊢
  exact ⟨by omega,low,le_rfl,Nat.le_add_right ..,le_rfl,charge,
    (Nat.size_le_size (Nat.le_of_add_right_le charge)).trans a.bits⟩

#print axioms prepared
#print axioms firstBase
#print axioms secondBase
#print axioms Allocated.ports
#print axioms Allocated.direct
#print axioms Allocated.paired
#print axioms Allocated.fallback

end CVPRelease.RoundArena
