import ExactCVP.ReleaseTurnStackOps

/-! # Frame layout, register discipline and endpoint contracts -/

namespace CVPRelease.TurnStack

open LinftySVP.Algorithm (Program State Memory run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg Checked)

open Spec (Coeff)
open OrientFork (Resident)

/-- Spill reserves 20 through 22. The two return registers and 212 stay out of the bank. -/
def Valid (rs : List Reg) : Prop :=
  Spill.Valid ptr rs ∧ ∀ r ∈ rs, r.val ≠ 217 ∧ r.val ≠ 225

def top (F : ℕ) (rs : List Reg) := F + 1 + rs.length

def pushOps (rs : List Reg) : Ops :=
  link ++ Spill.ops .save ptr 0 rs ++ advance rs.length

def popOps (rs : List Reg) : Ops :=
  unlink ++ Spill.ops .restore ptr 0 rs ++ publish

def push (rs : List Reg) : Text := block (pushOps rs)
def pop (rs : List Reg) : Text := block (popOps rs)

def pushWrites (F : ℕ) (rs : List Reg) := control ∪ rg F (1+rs.length)
def popWrites (rs : List Reg) := control ∪ Spill.registers rs

def ticks (rs : List Reg) := 8 + 3 * rs.length

theorem push_length (rs : List Reg) : (pushOps rs).length = ticks rs := by
  simp only [pushOps, List.length_append, Spill.ops_length, ticks]
  change 6 + _ + 2 = _
  omega

theorem pop_length (rs : List Reg) : (popOps rs).length = ticks rs := by
  simp only [popOps, List.length_append, Spill.ops_length, ticks]
  change 6 + _ + 2 = _
  omega

/-- Maximum width of the actual caller words, including the signed parent. -/
noncomputable def width (rs : List Reg) (m : Memory) :=
  max (bits (m 257)) (Spill.width .save 0 rs m)

variable {rs : List Reg} {r : Reg} {F G i n w : ℕ} {m a b v : Memory} {x : Coeff n}

theorem width_fit (le : width rs m ≤ w) (hi : i < rs.length) : bits (m rs[i].val) ≤ w :=
  Spill.width_le_iff.mp (le_trans (le_max_right ..) le : Spill.width .save 0 rs m ≤ w) i hi

theorem mem_control : i ∈ control ↔ i = 20 ∨ i = 21 ∨ i = 212 ∨ i = 257 := by
  simp [control]

theorem mem_push : i ∈ pushWrites F rs ↔ i ∈ control ∨ F ≤ i ∧ i < top F rs := by
  simp [pushWrites, top, Nat.add_assoc]

theorem mem_pop : i ∈ popWrites rs ↔ i ∈ control ∨ ∃ r ∈ rs, r.val = i := by
  rw [popWrites, Finset.mem_union, Spill.mem_registers]

theorem Valid.away (ok : Valid rs) (hr : r ∈ rs) : r.val ∉ control := by
  have h : r.val ≠ 212 ∧ (r.val < 20 ∨ 22 < r.val) := ok.1.2 r hr
  rw [mem_control]
  omega

theorem pop_high (hi : 258 ≤ i) : i ∉ popWrites rs := by
  rw [mem_pop, mem_control]
  rintro (h | ⟨r, _, h⟩) <;> omega

theorem Valid.ports (ok : Valid rs) (port : i = 217 ∨ i = 225) : i ∉ popWrites rs := by
  rw [mem_pop, mem_control]
  rintro (h | ⟨r, hr, h⟩)
  · omega
  · have := ok.2 r hr
    omega

/-- At an entry the active cursor is first free. All older frames can be nonzero. -/
structure Entry (F : ℕ) (m : Memory) : Prop where
  high : 265 ≤ F
  cursor : m 212 = (F : ℤ)
  clean : Guest.Clean F m

/-- A guest's two endpoint obligations for suspending the caller. -/
structure Protected (F : ℕ) (m a : Memory) : Prop where
  anchor : a 257 = m 257
  prior : ∀ i, 265 ≤ i → i < F → a i = m i

structure Returned (F : ℕ) (m : Memory) (x : Coeff n) (b : Memory) : Prop extends Protected F m b where
  row : Resident F x b

/-- Invariant at a frame boundary. It does not mention 212 or any low data register. -/
structure Saved (F : ℕ) (rs : List Reg) (m a : Memory) : Prop where
  high : 265 ≤ F
  anchor : a 257 = (F : ℤ)
  parent : a F = m 257
  words : ∀ i (hi : i < rs.length), a (F+1+i) = m rs[i].val
  prior : ∀ i, 265 ≤ i → i < F → a i = m i

structure Pushed (F : ℕ) (rs : List Reg) (m a : Memory) : Prop extends Saved F rs m a where
  cursor : a 212 = (top F rs : ℤ)
  frame : SameOutside (pushWrites F rs) m a

/-- The final memory compared to both the original caller m and the guest exit b. -/
structure Popped (rs : List Reg) (m b v : Memory) : Prop where
  frame : SameOutside (popWrites rs) b v
  parent : v 257 = m 257
  bank : ∀ r ∈ rs, v r.val = m r.val
  cursor : v 212 = b 225

/-- A completed call can itself serve as a guest. -/
structure Resumed (F : ℕ) (rs : List Reg) (m : Memory) (x : Coeff n) (v : Memory)
    : Prop extends Returned F m x v where
  bank : ∀ r ∈ rs, v r.val = m r.val
  cursor : v 212 = v 225
  allocated : Resident (top F rs) x v

theorem Saved.array (h : Saved F rs m a) :
    WordsAt a F (m 257 :: Spill.snapshot rs m) :=
  wordsAt_cons.mpr ⟨h.parent, Spill.saved_iff.mp h.words⟩

theorem Saved.keep (h : Saved F rs m a) (g : Protected (top F rs) a b) : Saved F rs m b := by
  have := h.high
  have stable := g.prior
  unfold top at stable
  exact ⟨h.high, g.anchor.trans h.anchor, (stable F h.high (by omega)).trans h.parent,
    fun j hj => (stable _ (by omega) (by omega)).trans (h.words j hj),
    fun j lo lt => (stable j lo (by omega)).trans (h.prior j lo lt)⟩

theorem Pushed.entry (h : Pushed F rs m a) (tail : Guest.Clean F m) : Entry (top F rs) a := by
  have := h.high
  have up : F ≤ top F rs := by unfold top; omega
  refine ⟨by omega, h.cursor, fun j hj => ?_⟩
  exact (h.frame j (by rw [mem_push, mem_control]; omega)).trans (tail j (by omega))

theorem Pushed.bank (h : Pushed F rs m a) (ok : Valid rs) (hr : r ∈ rs) :
    a r.val = m r.val := by
  have := h.high
  exact h.frame _ (by rw [mem_push]; exact not_or.mpr ⟨ok.away hr, by omega⟩)

theorem retain_row (row : Resident F x b) (le : G ≤ F) (ptr : v 217 = b 217)
    (stop : v 225 = b 225) (same : ∀ i, 258 ≤ i → v i = b i) : Resident G x v := by
  obtain ⟨p, T, first, last, hi, far, room, data, clean⟩ := row.pointer
  exact ⟨p, T, ptr.trans first, stop.trans last, hi, le.trans far, room,
    fun j => (same _ (by omega)).trans (data j),
    fun j hj => (same j (by omega)).trans (clean j hj)⟩

theorem Returned.weaken (h : Returned F m x b) (le : G ≤ F) : Returned G m x b :=
  ⟨⟨h.anchor, fun j lo lt => h.prior j lo (lt.trans_le le)⟩,
    retain_row h.row le rfl rfl (fun _ _ => rfl)⟩

theorem Popped.outputs (h : Popped rs m b v) (ok : Valid rs) :
    v 217 = b 217 ∧ v 225 = b 225 ∧ ∀ i, 258 ≤ i → v i = b i :=
  ⟨h.frame _ (ok.ports (.inl rfl)), h.frame _ (ok.ports (.inr rfl)),
   fun _ hi => h.frame _ (pop_high hi)⟩

theorem Popped.result (h : Popped rs m b v) (ok : Valid rs) (saved : Saved F rs m b)
    (row : Resident (top F rs) x b) : Resumed F rs m x v := by
  obtain ⟨first, last, same⟩ := h.outputs ok
  have alloc := retain_row row le_rfl first last same
  exact ⟨⟨⟨h.parent, fun j lo lt => (same j (by omega)).trans (saved.prior j lo lt)⟩,
    retain_row row (by unfold top; omega) first last same⟩, h.bank, h.cursor.trans last.symm, alloc⟩

theorem Resumed.again (h : Resumed F rs m x v) (hi : 265 ≤ F) :
    ∃ T, top F rs ≤ T ∧ Entry T v ∧ v 225 = (T : ℤ) := by
  obtain ⟨_, T, _, stop, _, far, _, _, clean⟩ := h.allocated.pointer
  have up := far
  unfold top at up
  exact ⟨T, far, ⟨by omega, h.cursor.trans stop, clean⟩, stop⟩

#print axioms push
#print axioms pop
#print axioms pushOps
#print axioms popOps
#print axioms Saved.keep
#print axioms Popped.result
#print axioms Resumed.again

end CVPRelease.TurnStack
