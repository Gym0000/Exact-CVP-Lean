import ExactCVP.ReleaseRiseFrameMoves

/-! # Memory contract at the two sides of a worker -/

namespace CVPRelease.RiseFrame

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_seq fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg)
open Spec (Coeff)
open FlagImage (Local Stage)

variable {F G R k w i j : ℕ} {m u v a b : Memory} {W : Window}
  {H : Program} {s t x y z : State} {xs : List (Coeff k)}

/-- The wrapper requires no initialized low word except its frontier.
The values of the other eight registers and the signed denominator are arbitrary. -/
structure Input (F : ℕ) (m : Memory) : Prop where
  high : 265 ≤ F
  free : m 164 = (F : ℤ)
  clean : Guest.Clean F m

def Prior (F : ℕ) (m a : Memory) := ∀ j, 257 ≤ j → j < F → a j = m j

/-- These are the only two equalities required of the worker's frame.
They are predicates on its endpoints. -/
structure Kept (F : ℕ) (a b : Memory) : Prop where
  anchor : b 159 = a 159
  heap : Prior (F+9) a b

structure Saved (F : ℕ) (m a : Memory) : Prop where
  high : 265 ≤ F
  anchor : a 159 = (F : ℤ)
  prior : Prior F m a
  order : Spill.Ordered .save F fields m a

structure Call (F : ℕ) (m a : Memory) : Prop extends Saved F m a where
  free : a 164 = ((F+9 : ℕ) : ℤ)
  clean : Guest.Clean (F+9) a
  frame : SameOutside (entryWrites F) m a

theorem Call.ports (h : Call F m a) (j : ℕ)
    (live : 160 ≤ j ∧ j ≤ 163 ∨ 165 ≤ j ∧ j ≤ 179 ∨ j = 205 ∨ j = 217 ∨ j = 218) :
    a j = m j := by
  have := h.high
  exact h.frame _ (by rw [mem_entry]; omega)

theorem Saved.words (h : Saved F m a) :
    WordsAt a F [m 160,m 161,m 162,m 163,m 165,m 166,m 205,m 217,m 218] :=
  Spill.saved_iff.mp h.order

theorem Saved.keep (h : Saved F m a) (q : Kept F a b) : Saved F m b := by
  have := h.high
  refine ⟨h.high,q.anchor.trans h.anchor,fun j lo hi =>
    (q.heap j lo (by omega)).trans (h.prior j lo hi),?_⟩
  intro i hi
  rw [fields_length] at hi
  exact (q.heap (F+i) (by omega) (by omega)).trans (h.order i hi)

theorem Saved.copy (h : Saved F m b) (c : Copied b u) : Saved F m u := by
  apply h.keep
  refine ⟨c.frame 159 (by decide),?_⟩
  intro j lo _
  exact c.frame _ (by simp [captureWrites]; omega)

/-- A pointwise statement for clients that use named registers. -/
structure Restored (m v : Memory) : Prop where
  height : v 160 = m 160
  rank : v 161 = m 161
  packed : v 162 = m 162
  denom : v 163 = m 163
  split : v 165 = m 165
  cap : v 166 = m 166
  original : v 205 = m 205
  cursor : v 217 = m 217
  left : v 218 = m 218

structure Return (F : ℕ) (m b v : Memory) : Prop extends Restored m v where
  saved : Saved F m v
  frontier : v 164 = b 113
  rows : v 167 = b 218
  count : v 168 = b 41
  frame : SameOutside exitWrites b v

theorem Return.high (q : Return F m b v) (j : ℕ) (lo : 219 ≤ j) : v j = b j :=
  q.frame _ (by rw [mem_exit]; omega)

theorem make_call (h : Input F m) (order : Spill.Ordered .save F fields m u)
    (move : Spill.Checked W publish u a publishWrites) (ptr : u 164 = (F : ℤ))
    (frame : SameOutside (entryWrites F) m a) : Call F m a := by
  have := h.high
  obtain ⟨anchor,next⟩ := publish_result ptr
  rw [move.out] at anchor next
  refine ⟨⟨h.high,anchor,?_,?_⟩,next,?_,frame⟩
  · intro j lo hi
    exact frame _ (by rw [mem_entry]; omega)
  · intro i hi
    exact (move.frame (F+i) (by simp [publishWrites]; omega)).trans (order i hi)
  · intro j hj
    exact (frame _ (by rw [mem_entry]; omega)).trans (h.clean j (by omega))

theorem make_return (h : Saved F m b) (c : Copied b u)
    (load : Spill.Ordered .restore F fields u v)
    (fr : SameOutside (Spill.writes .restore link F fields) u v)
    (frame : SameOutside exitWrites b v) : Return F m b v := by
  have eq (i : ℕ) (hi : i < fields.length) : v fields[i].val = m fields[i].val :=
    (load i hi).trans ((h.copy c).order i hi)
  have saved := h.keep (b := v) ⟨frame 159 (by decide),fun _ lo _ =>
    frame _ (by rw [mem_exit]; omega)⟩
  exact ⟨⟨eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide),
    eq 4 (by decide),eq 5 (by decide),eq 6 (by decide),eq 7 (by decide),eq 8 (by decide)⟩,
    saved,(fr 164 (by rw [Spill.writes]; decide)).trans c.frontier,(fr 167 (by rw [Spill.writes]; decide)).trans c.rows,
    (fr 168 (by rw [Spill.writes]; decide)).trans c.count,frame⟩

/-- The width charged twice is a function of exactly the nine original sources. -/
noncomputable def savedWidth (m : Memory) := Spill.width .save 0 fields m

theorem save_fits (bound : savedWidth m ≤ w) : Spill.Fits .save F fields m w :=
  fun i hi => (Spill.fits_width .save 0 fields m i hi).trans bound

theorem Saved.fits (h : Saved F m u) (bound : savedWidth m ≤ w) :
    Spill.Fits .restore F fields u w := by
  intro i hi
  have word : u (F+i) = m fields[i].val := h.order i hi
  change bits (u (F+i)) ≤ w
  rw [word]
  exact save_fits (F := F) bound i hi

theorem savedWidth_le : savedWidth m ≤ w ↔
    ∀ j, (160 ≤ j ∧ j ≤ 163) ∨ j = 165 ∨ j = 166 ∨ j = 205 ∨ j = 217 ∨ j = 218 →
      bits (m j) ≤ w := by
  have set (j : ℕ) : j ∈ Spill.registers fields ↔
      (160 ≤ j ∧ j ≤ 163) ∨ j = 165 ∨ j = 166 ∨ j = 205 ∨ j = 217 ∨ j = 218 := by
    simp [Spill.registers,fields]
    omega
  rw [savedWidth,Spill.width_le_iff]
  constructor
  · intro h j hj
    obtain ⟨r,hr,rfl⟩ := Spill.mem_registers.mp ((set j).mpr hj)
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
    exact h i hi
  · intro h i hi
    exact h _ ((set _).mp (Spill.mem_registers.mpr ⟨_,List.getElem_mem hi,rfl⟩))

#print axioms Call.ports
#print axioms Saved.words
#print axioms Saved.keep
#print axioms make_call
#print axioms make_return
#print axioms savedWidth_le

end CVPRelease.RiseFrame
