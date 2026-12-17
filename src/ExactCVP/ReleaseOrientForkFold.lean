import ExactCVP.ReleaseOrientForkRoute

/-! # Dense reply interface and the deterministic comparison

The dense slot supplies two optional rows in chronological order. Its
output layout may depend on the actual execution. This file handles the
fallback, the entire score fold, and the total pointer on every outcome.
-/

namespace CVPRelease.OrientFork

open LinftySVP.Algorithm (Memory Program State run bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment SameOutside Op testState testState_pc transfer
  transfer_pc transfer_mem)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)
open Spec (Basis Coeff)
open Edge (Fits RowAt TableAt ExactRun rowView)

variable {m n : ℕ}

open LinftySVP.Algorithm.Structured.Named.Op (lower)
variable {r : Request m n} {s y : Memory} {W : Window} {k : ℕ}

open ScoreFold (Reply value advance flag StreamAt)
abbrev Replies (n : ℕ) := Option (Coeff n) × Option (Coeff n)

/-- Logical annotation of the resident words returned by the dense slot.
Missing pointers are unconstrained. -/
structure Packet (n : ℕ) where
  first : Reply n
  second : Reply n
  desc : ℕ
  top : ℕ

def Packet.values (p : Packet n) : Replies n := (value p.first, value p.second)

def Request.combine (r : Request m n) (a : Replies n) := Orient.combine r.B r.t a.1 a.2

def Packet.selected (p : Packet n) (r : Request m n) := advance r.B r.t p.first p.second

def Packet.pointer (p : Packet n) (r : Request m n) :=
  ((p.selected r).map Prod.fst).getD p.top

def Request.foldWidth (r : Request m n) (b : ℕ) := ScoreRAM.wireWidth r.B r.t b
def Request.foldWindow (r : Request m n) (b H : ℕ) :=
  ScoreRAM.window (H+n) (r.foldWidth b) m n

/-- There is no scorer ABI or zero-row argument to supply. The slot
returns its descriptor address, free pointer and clean tail. -/
structure Delivered (r : Request m n) (b : ℕ) (p : Packet n) (s : Memory) : Prop where
  space : r.F ≤ p.top
  desc : s 222 = (p.desc : ℤ)
  top : s 225 = (p.top : ℤ)
  clean : Guest.Clean p.top s
  stream : StreamAt (r.foldWindow b p.top) (r.foldWidth b) s p.desc [p.first, p.second]

variable {b H : ℕ} {p : Packet n}

theorem stream_keep {d : ℕ} {xs : List (Reply n)} (ds : StreamAt W b s d xs)
    (fr : SameOutside low s y) : StreamAt W b y d xs := by
  induction xs generalizing d with
  | nil => exact ⟨ds.high, ds.finish, trivial⟩
  | cons a xs ih =>
    have hi := ds.high
    refine ⟨hi, ds.finish, ⟨(fr d (by rw [mem_low]; omega)).trans ds.head.tag, ?_⟩,
      (ih ds.tail).slots⟩
    intro z eq
    obtain ⟨ptr, loc, fit⟩ := ds.head.payload z eq
    have hz := loc.high
    exact ⟨(fr _ (by rw [mem_low]; omega)).trans ptr,
      ⟨hz, loc.finish, fun j => (fr _ (by rw [mem_low]; omega)).trans (loc.data j)⟩, fit⟩

theorem reserve_exact (a : ScoreArgs r s) (base : s 225 = (H : ℤ)) (hi : 258 ≤ H)
    (space : H+n ≤ W.hi) :
    ∃ y, ExactRun W (block reserveOps) s y 2 low ∧ ScoreArgs r y ∧
      y 222 = s 222 ∧ y 223 = (H : ℤ) ∧ y 225 = ((H+n : ℕ) : ℤ) := by
  have wt : bits (s 225) ≤ (W.env 0).width := by rw [base]; exact address_word (by omega)
  have wn : bits (s 211) ≤ (W.env 0).width := by rw [a.cols]; exact address_word (by omega)
  have safe : safeBlock W reserveOps s := by
    simp [reserveOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, Finsupp.update_apply,
      memoryAddresses, operands, a.zero, wt, wn]
    omega
  have written : writesIn low reserveOps s := by
    simp [reserveOps, writesIn, lower, Op.writeAddress, mem_low]
  refine ⟨_, ExactRun.ofBlock reserveOps safe written, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp [reserveOps, evalBlock, lower, Op.eval, Finsupp.update_apply, a.zero, a.rows,
      a.cols, a.matrix, a.target, base]

def Packet.ticks (p : Packet n) (m : ℕ) := 5 + (2 + ScoreFold.pairTicks m p.first p.second)

theorem Packet.rate (p : Packet n) (m : ℕ) : p.ticks m + 2 ≤ 34*((m+1)*(n+1)) + 38 := by
  have := (ScoreRAM.score_rate m n).2
  unfold ticks
  cases p.first <;> cases p.second <;>
    simp [ScoreFold.pairTicks, ScoreFold.stepTicks, ScoreFold.fetchTicks, ScoreFold.updateTicks,
      ScoreFold.commitTicks, ScoreFold.finishTicks] <;> omega

/-- Exact identities for the source, the optional winner and the total
coefficient. The pointer is p.top on two misses, never a stale payload. -/
structure Folded (r : Request m n) (p : Packet n) (y : Memory) : Prop where
  raw : Raw r y
  result : Resident r.F (r.combine p.values) y
  ptr : y 217 = (p.pointer r : ℤ)
  tail : y 225 = ((p.top+n : ℕ) : ℤ)
  tag : y 216 = flag (p.selected r)
  optional : ScoreFold.readWinner n y = DenseCoeff.choose r.B r.t [p.values.1, p.values.2]

theorem fold_sub : ScoreFold.clientWrites ⊆ low := by
  intro j hj
  rw [ScoreFold.mem_clientWrites, ScoreFold.mem_updateWrites] at hj
  rw [mem_low]
  omega

theorem selected_ptr (h : ScoreFold.Winner W b r.B r.t (p.selected r) y)
    (missing : p.first = none → p.second = none → y 217 = (p.top : ℤ)) :
    y 217 = (p.pointer r : ℤ) := by
  unfold Packet.pointer
  cases e : p.selected r with
  | none =>
    obtain ⟨hl, hr⟩ := (ScoreFold.advance_empty r.B r.t p.first p.second).mp e
    exact missing hl hr
  | some x => exact (h.payload x e).1

/-- Compare physically after installing the four original score inputs and
deriving the zero row from the returned clean bank. -/
theorem finish_exact (a : Raw r s) (h : Delivered r b p s) :
    ∃ y, ExactRun (r.foldWindow b p.top) finish s y (p.ticks m) low ∧ Folded r p y := by
  let V := r.foldWindow b p.top
  have hi := a.layout.high.trans h.space
  have space : r.F ≤ V.hi := h.space.trans (Nat.le_add_right ..)
  obtain ⟨x, setup, args, desc, top⟩ := score_exact a space
  obtain ⟨u, reserve, reg, cursor, backup, tail⟩ :=
    reserve_exact (W := V) args (top.trans h.top) hi le_rfl
  have pre := setup.frame.trans reserve.frame
  have old := a.keep (keep_low pre _)
  have ds := stream_keep h.stream pre
  have inputs : ScoreFold.Inputs V r.matrix r.target (r.foldWidth b) r.B r.t u :=
    ScoreFold.inputs_wire b a.layout.matrix.high a.layout.target.high
      (a.layout.matrix.last.trans space) (a.layout.target.last.trans space)
      reg.rows reg.cols reg.matrix reg.target old.matrix old.target
  have clean := clean_low pre hi h.clean
  have zero : ScoreFold.ZeroRow V n u :=
    ⟨p.top, backup, hi, le_rfl, fun _ => clean _ (Nat.le_add_right ..)⟩
  obtain ⟨y, trace, winner, loc, miss⟩ := ScoreFold.pair_exact inputs ds
    (cursor.trans (desc.trans h.desc)) (fun _ _ => zero) (ScoreRAM.window_fits ..)
  have out := ScoreFold.combined inputs ds trace.frame winner loc miss
  have path := setup.seq (reserve.seq (trace.toExactRun.enlarge fold_sub))
  have ptr := selected_ptr (r := r) (p := p) winner (fun l g => (miss l g).trans backup)
  have endPtr := (trace.frame 225 (by decide)).trans tail
  have resident : ScoreFold.Located V y (p.pointer r, r.combine p.values) := by
    have row := out.row
    rw [ptr, Int.toNat_natCast] at row
    exact row
  have endClean : Guest.Clean (p.top+n) y := by
    have oldClean := clean_low path.frame hi h.clean
    exact fun i le => oldClean i ((Nat.le_add_right ..).trans le)
  exact ⟨y, path, a.keep (keep_low path.frame _),
    ⟨p.pointer r, p.top+n, ptr, endPtr, resident.high, space, resident.finish, resident.data,
      endClean⟩, ptr, endPtr, winner.tag, out.optional⟩

theorem finish_runs (a : Raw r s) (h : Delivered r b p s) :
    Runs (r.foldWindow b p.top) finish s (p.ticks m) low (Folded r p) ∧
    PrefixIn finish s (p.ticks m) low := by
  obtain ⟨_, path, out⟩ := finish_exact a h
  exact ⟨path.runs out, path.writes⟩

#print axioms reserve_exact
#print axioms Packet.rate
#print axioms selected_ptr
#print axioms finish_exact
#print axioms finish_runs

end CVPRelease.OrientFork

