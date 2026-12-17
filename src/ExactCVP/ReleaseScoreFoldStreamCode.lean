import ExactCVP.ReleaseScoreFoldContract

/-!
# Fixed stream and two-call clients

Register 221 is the number of remaining replies, and 222 points at the
next two-word descriptor (flag, row address). An absent descriptor leaves
its second word unread. Register 224 holds one. The body physically loads
the next argument, calls updateText, and advances past the address word.

The two-call client sets its count internally, unrolls exactly two bodies,
then, only on double absence, takes the pointer in 223 to an all-zero row.
-/

namespace CVPRelease.ScoreFold

open LinftySVP.Algorithm (Memory Program State bits run)
open LinftySVP.Algorithm.Structured (At fragment SameOutside testState testState_pc Op
  transfer transfer_mem transfer_pc run_transfer)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log rowView)
open ScoreRAM
open Spec (Basis Coeff)
open CVPBase.Distance (key squared denominator)

open LinftySVP.Algorithm (bits_sub_bound addressBits)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open RSA.Machine.Primitives

def initOps : Ops := [.const ⟨216, by decide⟩ 0, .const ⟨224, by decide⟩ 1]

def flagOps : Ops :=
  [.load ⟨215, by decide⟩ ⟨222, by decide⟩,
   .add ⟨222, by decide⟩ ⟨222, by decide⟩ ⟨224, by decide⟩]

def pointerOps : Ops := [.load ⟨214, by decide⟩ ⟨222, by decide⟩]

def fetchText : Text :=
  .seq (block flagOps) (.ifPos ⟨215, by decide⟩ (block pointerOps) .skip)

def nextOps : Ops :=
  [.add ⟨222, by decide⟩ ⟨222, by decide⟩ ⟨224, by decide⟩,
   .sub ⟨221, by decide⟩ ⟨221, by decide⟩ ⟨224, by decide⟩]

def stepText : Text := .seq fetchText (.seq updateText (block nextOps))

def loopText : Text := .whilePos ⟨221, by decide⟩ stepText

def streamText : Text := .seq (block initOps) loopText

def streamProgram (pc : ℕ) : Program := fragment ctl (lowered streamText) pc

def countOps : Ops := [.const ⟨221, by decide⟩ 2]

def fallbackOps : Ops := [.mul ⟨217, by decide⟩ ⟨223, by decide⟩ ⟨224, by decide⟩]

def fallbackText : Text := .ifPos ⟨216, by decide⟩ .skip (block fallbackOps)

def pairText : Text :=
  .seq (block countOps) (.seq (block initOps) (.seq stepText (.seq stepText fallbackText)))

def pairProgram (pc : ℕ) : Program := fragment ctl (lowered pairText) pc

theorem stream_clean : coinFree (lowered streamText) = true := rfl
theorem stream_size : (lowered streamText).size = 63 := rfl
theorem pair_clean : coinFree (lowered pairText) = true := rfl
theorem pair_size : (lowered pairText).size = 119 := rfl

variable {m n w p q H L : ℕ} {W : Window} {s u y : Memory}
  {B : Basis m n} {t : Fin m → ℚ} {a c : Reply n} {x z : Row n}
variable {d : ℕ} {xs : List (Reply n)}

/-- Only present descriptors require a pointer, a row and a payload bound. -/
structure Slot (W : Window) (w : ℕ) (s : Memory) (d : ℕ) (c : Reply n) : Prop where
  tag : s d = flag c
  payload : ∀ z, c = some z → s (d+1) = (z.1 : ℤ) ∧ Located W s z ∧ Fits w z.2

def Slots (W : Window) (w : ℕ) (s : Memory) (d : ℕ) : List (Reply n) → Prop
  | [] => True
  | c :: xs => Slot W w s d c ∧ Slots W w s (d+2) xs

structure StreamAt (W : Window) (w : ℕ) (s : Memory) (d : ℕ) (xs : List (Reply n)) : Prop where
  high : 258 ≤ d
  finish : d + 2*xs.length ≤ W.hi
  slots : Slots W w s d xs

theorem Slots.keep (h : Slots W w s d xs) (high : 258 ≤ d) (fr : SameOutside clientWrites s y) :
    Slots W w y d xs := by
  induction xs generalizing d with
  | nil => trivial
  | cons c xs ih =>
    obtain ⟨slot, rest⟩ := h
    refine ⟨⟨(high_frame fr d high).trans slot.tag, ?_⟩, ih rest (by omega)⟩
    intro z e
    obtain ⟨ptr, loc, fit⟩ := slot.payload z e
    exact ⟨(high_frame fr _ (by omega)).trans ptr, loc.keep fr, fit⟩

theorem StreamAt.keep (h : StreamAt W w s d xs) (fr : SameOutside clientWrites s y) :
    StreamAt W w y d xs := ⟨h.high, h.finish, h.slots.keep h.high fr⟩

theorem StreamAt.tail (h : StreamAt W w s d (c :: xs)) :
    StreamAt W w s (d+2) xs := by
  have := h.high
  have e := h.finish
  rw [List.length_cons] at e
  exact ⟨by omega, by omega, h.slots.2⟩

theorem StreamAt.head (h : StreamAt W w s d (c :: xs)) : Slot W w s d c := h.slots.1

theorem StreamAt.space (h : StreamAt W w s d (c :: xs)) : d+2 ≤ W.hi := by
  have := h.tail.finish
  omega

structure Cursor (d k : ℕ) (s : Memory) : Prop where
  count : s 221 = (k : ℤ)
  addr : s 222 = (d : ℤ)
  one : s 224 = 1

theorem Cursor.control {k : ℕ} (h : Cursor d k s) : Cursor d k (s.update ctl 1) := by
  constructor <;> simp [show ctl = 256 from rfl, Finsupp.update_apply, h.count, h.addr, h.one]

theorem Cursor.keep {k : ℕ} (h : Cursor d k s) (fr : SameOutside updateWrites s y) :
    Cursor d k y :=
  ⟨(fr 221 (by decide)).trans h.count, (fr 222 (by decide)).trans h.addr,
   (fr 224 (by decide)).trans h.one⟩

def fetchTicks : Reply n → ℕ
  | none => 5
  | some _ => 4

def fetchLog (d : ℕ) : Reply n → Log
  | none => [some (.read d 0), none, none, none, none]
  | some z => [some (.read d 1), none, none, some (.read (d+1) z.1)]

def stepTicks (m : ℕ) (a c : Reply n) : ℕ := fetchTicks c + (updateTicks m a c + 2)

def stepLog (p q d : ℕ) (B : Basis m n) (t : Fin m → ℚ) (a c : Reply n) : Log :=
  fetchLog d c ++ (updateLog p q B t a c ++ [none,none])

theorem step_no_stores (p q d : ℕ) (B : Basis m n) (t : Fin m → ℚ) (a c : Reply n) :
    stores (stepLog p q d B t a c) = [] := by
  rw [stepLog, stores_append, stores_append, update_no_stores]
  cases c <;> rfl

/-- The only indirect access during a missing iteration reads its tag. -/
theorem missing_step (p q d : ℕ) (B : Basis m n) (t : Fin m → ℚ) (a : Reply n) :
    stepTicks m a none = 10 ∧
    stepLog p q d B t a none = [some (.read d 0),none,none,none,none,none,none,none,none,none] :=
  ⟨rfl, rfl⟩

#print axioms initOps
#print axioms flagOps
#print axioms pointerOps
#print axioms fetchText
#print axioms nextOps
#print axioms stepText
#print axioms loopText
#print axioms countOps
#print axioms fallbackOps
#print axioms fallbackText
#print axioms streamText
#print axioms streamProgram
#print axioms pairText
#print axioms pairProgram
#print axioms stream_clean
#print axioms stream_size
#print axioms pair_clean
#print axioms pair_size
#print axioms Slots.keep
#print axioms StreamAt.head
#print axioms StreamAt.tail
#print axioms StreamAt.space
#print axioms Cursor.keep
#print axioms Cursor.control
#print axioms step_no_stores
#print axioms StreamAt.keep
#print axioms missing_step

end CVPRelease.ScoreFold
