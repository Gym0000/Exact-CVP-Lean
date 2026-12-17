import ExactCVP.ReleaseIntegerTable
import ExactCVP.ReleaseTicket
import ExactCVP.ReleaseLookup
import ExactCVP.ReleaseDraw
import ExactCVP.ReleaseSetupCounters

/-!
# Bounded draws from an inclusive cumulative array

Inputs 210 through 214 hold the array base, row count, attempt limit,
tape start and fallback row. The text preserves all five. It returns the
selected row in 215 and an exhaustion bit in 216. The bit is one even
when zero attempts were requested and zero on every success.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.PickTicket

/-- Load the total from the last row. Feed its predecessor to the size counter. -/
def fetchTotal : Ops :=
  [.const r[20] 1, .sub r[21] r[211] r[20], .add r[21] r[210] r[21],
   .load r[204] r[21], .sub r[20] r[204] r[20]]

/-- Install the packer descriptor, remaining count, and exhaustion result. -/
def startTape : Ops :=
  [.const r[22] 0, .add r[203] r[212] r[22], .add r[200] r[213] r[22],
   .add r[201] r[21] r[22], .add r[215] r[214] r[22], .const r[216] 1]

def prepare : Text := .seq (block fetchTotal) (.seq Setup.sizeText (block startTape))

/-- The strict guard uses the signed difference between the total and the word. -/
def compareWord : Ops := [.sub r[24] r[204] r[20]]

/-- Reuse the packer's final cursor, zero and one. -/
def advance : Ops := [.add r[200] r[21] r[22], .sub r[203] r[203] r[23]]

/-- Stop further attempts and hand the accepted word to binary search. -/
def handoff : Ops :=
  [.const r[203] 0, .add r[202] r[20] r[203], .add r[200] r[210] r[203],
   .add r[201] r[211] r[203], .const r[216] 0]

def publish : Ops := [.add r[215] r[20] r[203]]
def accept : Text := .seq (block handoff) (.seq Ticket.search (block publish))
def branch : Text := .ifPos r[24] accept (block advance)
def trial : Text := .seq (.seq Draw.packText (block compareWord)) branch
def attempts : Text := .whilePos r[203] trial

/-- Fixed returning code. Its shape is independent of every input. -/
def pickText : Text := .seq prepare attempts

theorem text_size : (lowered pickText).size = 74 := rfl
theorem clean : coinFree (lowered pickText) = true := rfl

def writes : Finset ℕ := Ticket.writes ∪ rg 200 5 ∪ rg 215 2

@[simp] theorem mem_writes {a : ℕ} :
    a ∈ writes ↔ a = 256 ∨ 20 ≤ a ∧ a < 28 ∨ 200 ≤ a ∧ a < 205 ∨ 215 ≤ a ∧ a < 217 := by
  simp only [writes, Finset.mem_union, Ticket.mem_writes, mem_rg]
  omega

theorem ctrl_mem : ctl ∈ writes := mem_writes.mpr (.inl rfl)

theorem ticket_sub : Ticket.writes ⊆ writes := by
  intro a ha
  rw [Ticket.mem_writes] at ha
  rw [mem_writes]
  omega

theorem draw_sub : Draw.writes ⊆ writes := by
  intro a ha
  simp only [Draw.writes, Finset.mem_insert, Finset.mem_singleton] at ha
  rw [mem_writes]
  omega

theorem size_sub : Setup.loopWrites ⊆ writes := by
  intro a ha
  simp only [Setup.loopWrites, Finset.mem_insert, Finset.mem_singleton] at ha
  rw [mem_writes]
  omega

theorem high_out {a : ℕ} (ha : 256 < a) : a ∉ writes := by rw [mem_writes]; omega

variable {n T base src r k : ℕ} {w : Window} {m u : Memory}
  {A : Fin n → ℕ} {i₀ : Fin n} {x : Weights.FlatTape (Weights.Pure.total A) r}

/-- A common charge for two address ranges and the two data sizes.
The read-only regions may share cells if their contents agree. -/
structure Bounds (w : Window) (base n src r T : ℕ) : Prop where
  room : 256 < w.hi
  arrayAway : ∀ i < n, base+i ∉ writes
  tapeAway : ∀ j < r * Nat.clog 2 T, src+j ∉ writes
  arrayEnd : base + n ≤ w.hi
  tapeEnd : src + r * Nat.clog 2 T ≤ w.hi
  totalBits : T.size ≤ w.width
  countBits : r.size ≤ w.width

theorem Bounds.of_high (hb : 256 < base) (hs : 256 < src)
    (fit : base+n ≤ w.hi) (tape : src + r * Nat.clog 2 T ≤ w.hi)
    (wt : T.size ≤ w.width) (wr : r.size ≤ w.width) : Bounds w base n src r T :=
  ⟨by omega, fun _ _ => high_out (by omega), fun _ _ => high_out (by omega),
    fit, tape, wt, wr⟩

/-- The same pricing works when the caller moves to the next attempt. -/
theorem Bounds.tail (b : Bounds w base n src (r+1) T) :
    Bounds w base n (src + Nat.clog 2 T) r T := by
  have := b.tapeEnd
  rw [Nat.succ_mul] at this
  refine ⟨b.room, b.arrayAway, ?_, b.arrayEnd, by omega, b.totalBits,
    (Nat.size_le_size (Nat.le_succ _)).trans b.countBits⟩
  intro j hj
  rw [Nat.add_assoc]
  apply b.tapeAway
  rw [Nat.succ_mul]
  omega

theorem size_pred (pos : 0 < T) : (T - 1).size = Nat.clog 2 T := by
  apply eq_of_forall_ge_iff
  intro j
  rw [Nat.size_le, Nat.clog_le_iff_le_pow (by decide)]
  omega

theorem clog_le_size (pos : 0 < T) : Nat.clog 2 T ≤ T.size := by
  rw [← size_pred pos]
  exact Nat.size_le_size (Nat.sub_le ..)

/-- The descriptor and the inclusive words suffice. No array of raw weights is required. -/
structure Table (m : Memory) (base : ℕ) (A : Fin n → ℕ) : Prop where
  ptr : m 210 = (base : ℤ)
  len : m 211 = (n : ℤ)
  cells : ∀ i : Fin n, m (base + i.val) = (Weights.cumulative A i : ℤ)

structure Entry (m : Memory) (base src : ℕ) (A : Fin n → ℕ) (i₀ : Fin n)
    (x : Weights.FlatTape (Weights.Pure.total A) r) : Prop extends Table m base A where
  count : m 212 = (r : ℤ)
  start : m 213 = (src : ℤ)
  fallback : m 214 = (i₀.val : ℤ)
  tape : Pilot.B.Tagged m src (List.ofFn x)

theorem Table.last (e : Table m base A) (hn : 0 < n) :
    m (base + (n - 1)) = (Weights.Pure.total A : ℤ) := by
  rw [Weights.Pure.total_eq, ← Lookup.total_eq A hn]
  exact e.cells ⟨n - 1, by omega⟩

theorem Table.frame (e : Table m base A) (away : ∀ i < n, base+i ∉ writes)
    (fr : SameOutside writes m u) :
    Table u base A :=
  ⟨(fr 210 (by simp)).trans e.ptr, (fr 211 (by simp)).trans e.len,
    fun i => (fr _ (away i.val i.isLt)).trans (e.cells i)⟩

theorem Entry.frame (e : Entry m base src A i₀ x)
    (b : Bounds w base n src r (Weights.Pure.total A)) (fr : SameOutside writes m u) :
    Entry u base src A i₀ x :=
  ⟨e.toTable.frame b.arrayAway fr, (fr 212 (by simp)).trans e.count,
    (fr 213 (by simp)).trans e.start, (fr 214 (by simp)).trans e.fallback,
    fun i => (fr _ (b.tapeAway i.val (by simpa using i.isLt))).trans (e.tape i)⟩

#print axioms pickText
#print axioms text_size
#print axioms clean
#print axioms Entry.frame

end CVPRelease.PickTicket
