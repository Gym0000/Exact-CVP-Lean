import ExactCVP.ReleasePaidFold
import ExactCVP.ReleaseForestArgs
import ExactCVP.ReleaseAppendRoots
import ExactCVP.ReleaseSmallDispatch

/-!
# The fixed register bank shared by both physical tree kernels

The reservation for root rows precedes all per-tree storage. The fresh
cursor may change after every tree, but the original shared table and
its parameters live strictly before the reservation.
-/
namespace CVPRelease.ForestLoop
open LinftySVP.Algorithm (Memory Program State WellFormed)
open Spec (Coeff)
open ForestArgs (Args)
open AppendRoots (Controller)
open FlagImage (Stage Local)

structure Batch where
  d : ℕ
  r : ℕ
  j : ℕ
  k : ℕ
  cap : ℕ
  count : ℕ
  base : ℕ

namespace Batch
variable (t : Batch)

abbrev n := 15*t.d+t.r
abbrev Row := Coeff t.n
def slots := t.count*t.cap
def start := t.base + t.slots*t.n
def last (step : ℕ) := t.start + t.count*step

def fromArgs (x : Args) : Batch := ⟨x.d,x.tail,x.j,x.arrivals,x.cap,x.reps,x.f⟩

theorem rank (x : Args) (h : x.Valid) : (fromArgs x).n = x.l := x.split_eq h

theorem start_eq (x : Args) (h : x.Valid) : (fromArgs x).start = x.frontier := by
  rw [start,rank x h];rfl

end Batch

def cursor (s : State) := (s.mem 113).toNat

structure Header (t : Batch) (p : ℕ) (u : Memory) : Prop where
  dim : u 100 = (t.d:ℤ)
  cols : u 101 = (t.r:ℤ)
  level : u 102 = (t.j:ℤ)
  arrivals : u 103 = (t.k:ℤ)
  limit : u 116 = (t.cap:ℤ)
  free : u 113 = (p:ℤ)

structure Frame (t : Batch) (m u : Memory) : Prop where
  fixed : ∀ i, 140 ≤ i → i < 160 → u i = m i
  old : ∀ i, 256 < i → i < t.base → u i = m i

structure Ready (t : Batch) (old : Memory) (step left : ℕ) (xs : List t.Row)
    (s : State) : Prop where
  live : s.halted = false
  high : 265 ≤ t.base
  header : Header t (cursor s) s.mem
  control : Controller t.base left xs s.mem
  frame : Frame t old s.mem
  clean : Guest.Clean (cursor s) s.mem
  count : left ≤ t.count
  room : xs.length + left*t.cap ≤ t.slots
  low : t.start ≤ cursor s
  top : cursor s ≤ t.start + (t.count-left)*step

/-- Every successful tree can be chained at the true next cursor. No
blank cells are required inside the concatenation reservation. -/
structure Turn (t : Batch) (step left : ℕ) (xs : List t.Row)
    (s : State) (ys : List t.Row) (z : State) : Prop where
  live : z.halted = false
  header : Header t (cursor z) z.mem
  control : Controller t.base left (xs++ys) z.mem
  frame : Frame t s.mem z.mem
  clean : Guest.Clean (cursor z) z.mem
  count : ys.length ≤ t.cap
  low : cursor s ≤ cursor z
  top : cursor z ≤ cursor s + step

variable {t : Batch} {step left : ℕ} {s u z : State} {m : Memory} {xs ys : List t.Row}

theorem Ready.boot (x : Args) (valid : x.Valid) (high : 265 ≤ x.f)
    (h : ForestArgs.Header x s.mem) (fresh : Guest.Clean x.frontier s.mem)
    (live : s.halted = false) (step : ℕ) :
    Ready (Batch.fromArgs x) s.mem step x.reps [] s := by
  have eq : cursor s = x.frontier := by rw [cursor,h.free,Int.toNat_natCast]
  refine ⟨live,high,⟨h.split,h.suffix,h.inner,h.records,h.limit,eq.symm ▸ h.free⟩,
    Controller.empty (by change 256 < x.f;omega) h.used h.base h.remaining,
    ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩,eq.symm ▸ fresh,le_rfl,?_,?_,?_⟩
  · rw [List.length_nil,zero_add];exact le_rfl
  · rw [Batch.start_eq x valid,eq]
  · rw [Batch.start_eq x valid,eq];exact Nat.le_add_right ..

theorem Ready.upper (h : Ready t m step left xs s) : cursor s ≤ t.last step :=
  h.top.trans (Nat.add_le_add_left (Nat.mul_le_mul_right step (Nat.sub_le ..)) _)

theorem Ready.positive (h : Ready t m step left xs s) : 265 ≤ cursor s :=
  h.high.trans ((Nat.le_add_right ..).trans h.low)

theorem Ready.advance (h : Ready t m step (left+1) xs s) (a : Turn t step left xs s ys z) :
    Ready t m step left (xs++ys) z := by
  have eq : t.count-left = (t.count-(left+1))+1 := by have := h.count;omega
  have next := h.room
  rw [Nat.succ_mul] at next
  have := a.count
  refine ⟨a.live,h.high,a.header,a.control,⟨?_,?_⟩,a.clean,
    (Nat.le_succ _).trans h.count,?_,h.low.trans a.low,?_⟩
  · exact fun i lo hi => (a.frame.fixed i lo hi).trans (h.frame.fixed i lo hi)
  · exact fun i lo hi => (a.frame.old i lo hi).trans (h.frame.old i lo hi)
  · rw [List.length_append];omega
  · rw [eq,Nat.succ_mul,← Nat.add_assoc]
    exact a.top.trans (Nat.add_le_add_right h.top _)

theorem Ready.change (h : Ready t m step left xs s)
    (live : z.halted = false) (eq : z.mem = s.mem) : Ready t m step left xs z := by
  have c : cursor z = cursor s := by rw [cursor,cursor,eq]
  refine ⟨live,h.high,?_,?_,?_,?_,h.count,h.room,c.symm ▸ h.low,c.symm ▸ h.top⟩
  all_goals first | rw [c,eq] | rw [eq]
  exacts [h.header,h.control,h.frame,h.clean]

theorem Ready.room_for (h : Ready t m step (left+1) xs s) :
    AppendRoots.cursor t.base xs + t.cap*t.n ≤ t.start := by
  have le := Nat.mul_le_mul_right t.n (show xs.length+t.cap ≤ t.slots by
    have e := h.room;rw [Nat.succ_mul] at e;omega)
  rw [Nat.add_mul] at le
  unfold AppendRoots.cursor Batch.start
  omega

#print axioms Batch.fromArgs
#print axioms Ready.advance
#print axioms Ready.room_for
end CVPRelease.ForestLoop
