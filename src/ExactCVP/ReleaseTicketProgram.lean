import ExactCVP.ReleaseTicketSpec
import ExactCVP.ReleaseTicketControl

/-! A fixed binary search fragment. Only registers 20 through 27 and the
compiler control cell can change. No scratch value is needed at entry. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Ticket

/-- Registers 200, 201 and 202 hold the pointer, record count and ticket.
Registers 20, 21 and 22 track lo, hi and hi - lo respectively. -/
def setup : Ops :=
  [.const r[20] 0, .add r[21] r[201] r[20], .add r[22] r[201] r[20],
   .const r[23] 2, .const r[24] 1]

/-- Compute mid as lo + (hi - lo) / 2. Only the pointer plus mid is
dereferenced. The signed difference in 27 is the strict comparison. -/
def probe : Ops :=
  [.ediv r[25] r[22] r[23], .add r[26] r[20] r[25], .add r[27] r[200] r[26],
   .load r[27] r[27], .sub r[27] r[27] r[202]]

def leftOps : Ops := [.add r[21] r[20] r[25]]
def rightOps : Ops := [.add r[20] r[26] r[24]]
def refresh : Ops := [.sub r[22] r[21] r[20]]

def chooseHalf : Text := .ifPos r[27] (block leftOps) (block rightOps)
def body : Text := .seq (block probe) (.seq chooseHalf (block refresh))
def loop : Text := .whilePos r[22] body

/-- Fixed returning text, with the result in direct register 20. -/
def search : Text := .seq (block setup) loop

theorem clean : coinFree (lowered search) = true := rfl

def writes : Finset ℕ := insert 256 (Finset.Ico 20 28)

@[simp] theorem mem_writes {a : ℕ} : a ∈ writes ↔ a = 256 ∨ 20 ≤ a ∧ a < 28 := by
  simp [writes]

theorem ctrl_mem : ctl ∈ writes := mem_writes.mpr (.inl rfl)

theorem writes_subset_temps : writes ⊆ temps := by
  intro a ha
  rw [mem_writes] at ha
  rw [mem_temps]
  omega

variable {N base t lo hi : ℕ} {w : Window} {m u : Memory} {p : Fin N → ℕ}

/-- Array and descriptor in caller memory. -/
structure Entry (m : Memory) (base : ℕ) (p : Fin N → ℕ) (t : ℕ) : Prop where
  ptr : m 200 = (base : ℤ)
  len : m 201 = (N : ℤ)
  ticket : m 202 = (t : ℤ)
  cells : ∀ i : Fin N, m (base+i.val) = (p i : ℤ)

/-- Address limits apply to the direct bank and the resident words.
The ticket and cumulative values only have data-width bounds. -/
structure Bounds (w : Window) (base : ℕ) (p : Fin N → ℕ) (t : ℕ) : Prop where
  room : 256 < w.hi
  away : Disjoint writes (rg base N)
  fits : base + N ≤ w.hi
  ticket : bits (t : ℤ) ≤ w.width
  cells : ∀ i, bits (p i : ℤ) ≤ w.width

theorem Bounds.of_high (hne : 0 < N) (high : 256 < base) (fits : base + N ≤ w.hi)
    (ticket : bits (t : ℤ) ≤ w.width) (cells : ∀ i, bits (p i : ℤ) ≤ w.width) :
    Bounds w base p t :=
  ⟨by omega, (temps_disjoint_rg high).mono_left writes_subset_temps, fits, ticket, cells⟩

theorem Entry.frame (e : Entry m base p t) (b : Bounds w base p t)
    (fr : SameOutside writes m u) : Entry u base p t where
  ptr := (fr 200 (by simp)).trans e.ptr
  len := (fr 201 (by simp)).trans e.len
  ticket := (fr 202 (by simp)).trans e.ticket
  cells i := (fr _ (fun h => Finset.disjoint_left.mp b.away h
    (mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩))).trans (e.cells i)

/-- Register values at a loop test. -/
structure Cursor (m : Memory) (lo hi : ℕ) : Prop where
  lower : m 20 = (lo : ℤ)
  upper : m 21 = (hi : ℤ)
  gap : m 22 = ((hi-lo : ℕ) : ℤ)
  two : m 23 = 2
  one : m 24 = 1

theorem Cursor.back (c : Cursor m lo hi) : Cursor (m.update ctl 1) lo hi := by
  change Cursor (m.update 256 1) lo hi
  constructor <;> simp [Finsupp.update_apply, c.lower, c.upper, c.gap, c.two, c.one]

theorem setup_path (b : Bounds w base p t) (e : Entry m base p t) :
    ∃ u, Path w writes (block setup) m u 5 [] ∧ Cursor u 0 N := by
  have room := b.room
  have fits := b.fits
  have len : addressBits N ≤ (w.env 0).width := address_word (w := w) (i := N) (by omega)
  have zero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have one : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have two : bits (2 : ℤ) ≤ (w.env 0).width := address_word (i := 2) (by omega)
  have safe : safeBlock w setup m := by
    simp [setup, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, e.len, len, zero, one, two]
    omega
  have written : writesIn writes setup m := by
    simp [setup, writesIn, Named.Op.lower, Op.writeAddress]
  refine ⟨_, Path.block setup safe written, ?_⟩
  constructor <;> simp [setup, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, e.len]

end CVPRelease.Ticket
