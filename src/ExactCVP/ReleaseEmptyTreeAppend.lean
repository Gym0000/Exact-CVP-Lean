import ExactCVP.ReleaseEmptyTreeOutput

/-! # The real chronological collector at the peel exit -/

namespace CVPRelease.EmptyTree
open LinftySVP.Algorithm (Memory Program State run run_add bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP CVP.BinaryFiber CVP.IntegerAveraging
open FlagImage (Stage Local)
open CVPRelease.Flow (Exit Segment)
open Guest (Clean)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

open AppendRoots (Controller cursor)

namespace Args
variable (a : Args)

def dst := a.base+a.old*a.n
noncomputable def words (x : a.Label) := (a.roots x).length*a.n
noncomputable def copyTicks (x : a.Label) := AppendRoots.ticks (a.words x)
noncomputable def copyWrites (x : a.Label) := AppendRoots.writes a.dst (a.words x)

open RouteKeysRAM.Table (bitCount)

def copyRate (pc : ℕ) := AppendRoots.timeRate a.n 0 (bitCount a.old)
  (bitCount a.left) (a.peelAddress (pc+1167))

theorem copy_le (x : a.Label) : a.copyTicks x ≤ (a.B+1)*(8*a.n+13) :=
  (AppendRoots.ticks_le ..).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (a.cap x)))

end Args

/-- Only the old list is resident. The controller need not have zeroed
the unused part of the reservation. -/
structure Room (a : Args) (xs : List (Vec a.n)) (m : Memory) : Prop where
  positive : 0 < a.left
  high : 256 < a.base
  length : xs.length = a.old
  prior : WordsAt m a.base (cw xs)
  fits : ∀ x, a.dst+a.words x ≤ a.p

variable {a : Args} {x : a.Label} {xs : List (Vec a.n)} {m : Memory}
  {P : Program} {s z y : State} {v : a.Matrix → State}
  {out final copied : a.Label → State} {delay : a.Label → ℕ}

namespace Room

theorem of_quota (pos : 0 < a.left) (high : 256 < a.base) (length : xs.length = a.old)
    (prior : WordsAt m a.base (cw xs)) (size : a.base+(a.old+a.B)*a.n ≤ a.p) :
    Room a xs m := by
  rw [Nat.add_mul,← Nat.add_assoc] at size
  exact ⟨pos,high,length,prior,fun x =>
    (Nat.add_le_add_left (Nat.mul_le_mul_right a.n (a.cap x)) a.dst).trans size⟩

variable (room : Room a xs m)
include room

theorem ptr : cursor a.base xs = a.dst := by rw [cursor,room.length,Args.dst]

theorem below (x : a.Label) :
    AppendRoots.Below (a.source x) (cursor a.base (xs++a.roots x)) := by
  apply (a.below x).mono
  rw [AppendRoots.cursor_append,room.ptr]
  exact room.fits x

theorem dstHigh : 256 < a.dst := room.high.trans_le (Nat.le_add_right ..)

end Room

theorem Peeled.controller (h : Peeled a s x z) (room : Room a xs s.mem) :
    Controller a.base (a.left-1+1) xs z.mem := by
  have pos := room.positive
  have len := room.length
  have ge := room.high
  have top := room.fits x
  refine ⟨ge,by rw [h.old,len],h.base,by rw [h.left,Nat.sub_add_cancel pos],?_⟩
  intro i
  have lim : i.val < a.old*a.n := by rw [← len,← AppendRoots.cw_size]; exact i.isLt
  have below : a.base+i.val < a.dst := Nat.add_lt_add_left lim _
  exact (h.frame _ (tree_high (by omega) (.inl (by omega)))).trans (room.prior i)

/-- The original output is still valid after the append. -/
structure Collected (a : Args) (xs : List (Vec a.n)) (s : State) (x : a.Label) (y : State) :
    Prop where
  pc : y.pc = s.pc+1187
  live : y.halted = false
  output : PeelRAM.Output (a.source x) a.B y.mem
  data : Data a x y.mem
  controller : Controller a.base (a.left-1) (xs++a.roots x) y.mem
  frame : SameOutside (treeWrites a x ∪ a.copyWrites x) s.mem y.mem

abbrev Copy (P : Program) (a : Args) (xs : List (Vec a.n)) (x : a.Label) (z y : State) :=
  AppendRoots.Physical P (a.source x) a.B a.base (a.left-1) xs z y

theorem copy_frame (room : Room a xs s.mem) (r : Copy P a xs x z y) :
    SameOutside (a.copyWrites x) z.mem y.mem := by
  have fr := r.returned.frame
  change SameOutside (AppendRoots.writes (cursor a.base xs) (a.words x)) z.mem y.mem at fr
  rw [room.ptr] at fr
  exact fr

theorem collect (room : Room a xs s.mem) (h : Peeled a s x z) (r : Copy P a xs x z y) :
    Collected a xs s x y := by
  have fr := copy_frame room r
  have high := room.dstHigh
  have top := room.fits x
  have regs (q : ℕ) (lo : 100 ≤ q) (up : q ≤ 230) (u : q ≠ 117) (v : q ≠ 119) :
      y.mem q = z.mem q := AppendRoots.bank high fr (by omega) (by omega) u v
  have heap (q : ℕ) (b : a.p ≤ q) : y.mem q = z.mem q :=
    AppendRoots.outside fr (by omega) (.inr (top.trans b))
  exact ⟨by rw [r.returned.pc,h.pc,AppendRoots.size],r.returned.live,
    AppendRoots.keep_output h.output (a.below x) (fun q lo up => regs q lo (by omega)) heap,
    h.data.keep (fun q lo up _ _ _ => regs q lo up) heap,
    r.returned.value.controller,h.frame.union_trans fr⟩

theorem copy_time (room : Room a xs s.mem) (h : Peeled a s x z) (r : Copy P a xs x z y) :
    y.time ≤ z.time + ((a.roots x).length+1)*a.copyRate s.pc := by
  have t := r.time
  change y.time ≤ z.time + AppendRoots.timeBound (a.source x) a.B xs.length (a.left-1) z.pc at t
  rw [AppendRoots.timeBound,AppendRoots.charge,a.coeff x,room.length,
    Nat.sub_add_cancel room.positive,h.pc] at t
  exact t

structure Appended (P : Program) (s : State) (a : Args) (xs : List (Vec a.n))
    (v : a.Matrix → State) (out final copied : a.Label → State) (delay : a.Label → ℕ) : Prop
    extends Execution P s a v out final delay where
  room : Room a xs s.mem
  copy : ∀ x, Copy P a xs x (final x) (copied x)

theorem append (h : Input a s.mem) (room : Room a xs s.mem) (live : s.halted = false)
    (site : At P s.pc (image withAppend s.pc)) :
    ∃ v out final copied delay, Appended P s a xs v out final copied delay := by
  obtain ⟨v,out,final,delay,r⟩ := execute h live site.first
  have step (x : a.Label) : ∃ y, Copy P a xs x (final x) y := by
    have installed : At P (final x).pc (AppendRoots.code (final x).pc) := by
      rw [r.pc]
      exact site.second
    have peel := r.peeled x
    exact AppendRoots.placed peel.output (peel.controller room)
      (AppendRoots.Below.room (room.below x)) peel.live installed
  choose copied copy using step
  exact ⟨v,out,final,copied,delay,r,room,copy⟩

namespace Appended
variable (r : Appended P s a xs v out final copied delay)
include r

theorem result (x : a.Label) : Collected a xs s x (copied x) :=
  collect r.room (r.peeled x) (r.copy x)

theorem copy_run (x : a.Label) :
    run P (a.copyTicks x) (final x) = PMF.pure (copied x) := (r.copy x).returned.span.run

theorem charge (x : a.Label) :
    (copied x).time ≤ (final x).time + (a.B+1)*a.copyRate s.pc :=
  (copy_time r.room (r.peeled x) (r.copy x)).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ (a.cap x))) _)

theorem library (x : a.Label) :
    Runs (AppendRoots.window (a.source x) a.B a.old (a.left-1)) AppendRoots.program
      (final x).mem (a.copyTicks x) (a.copyWrites x)
      (fun m => m = (copied x).mem ∧ AppendRoots.Result (a.source x) a.B
        a.base (a.left-1) xs (final x).mem m) ∧
    PrefixIn AppendRoots.program (final x).mem (a.copyTicks x) (a.copyWrites x) ∧
    SameOutside (a.copyWrites x) (final x).mem (copied x).mem := by
  have e := (r.copy x).runs
  have p := (r.copy x).returned.prefixIn
  change Runs (AppendRoots.window (a.source x) a.B xs.length (a.left-1)) AppendRoots.program
      (final x).mem (a.copyTicks x) (AppendRoots.writes (cursor a.base xs) (a.words x))
      (fun m => m = (copied x).mem ∧ AppendRoots.Result (a.source x) a.B
        a.base (a.left-1) xs (final x).mem m) at e
  change PrefixIn AppendRoots.program (final x).mem (a.copyTicks x)
    (AppendRoots.writes (cursor a.base xs) (a.words x)) at p
  rw [r.room.ptr,r.room.length] at e
  rw [r.room.ptr] at p
  exact ⟨e,p,copy_frame r.room (r.copy x)⟩

end Appended

#print axioms Args.copyRate
#print axioms append
#print axioms Appended.result
#print axioms Appended.charge
#print axioms Appended.library
end CVPRelease.EmptyTree
