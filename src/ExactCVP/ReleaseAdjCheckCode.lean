import ExactCVP.ReleaseAdjCheckRatio

/-!
# A single pass over two resident arrays

The descending count is in 20. The cursors in 22 and 23 advance together.
The previous pair in 24 and 25 starts at zero. Registers 26 and 27 hold the
two new words and 28 and 29 hold the arithmetic. On rejection 30 records
the right index of the last failed comparison. Only 220 is the result flag.
-/

namespace CVPRelease.AdjCheck

open LinftySVP.Algorithm (bits addressBits Memory bits_mul_bound bits_add_bound
  bits_sub_bound)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open CacheRAM (Materialized diagonals predecessors targets cells)

variable {n a w k l : ℕ} {s u : Memory} {C : Cache n} {W : Window}

def initOps : Ops :=
  [.const r[21] 1, .mul r[20] r[210] r[21], .mul r[22] r[210] r[210],
   .add r[22] r[211] r[22], .add r[22] r[22] r[210], .add r[23] r[22] r[210],
   .const r[24] 0, .const r[25] 0, .const r[220] 1]

def fetchOps : Ops :=
  [.load r[26] r[22], .load r[27] r[23],
   .mul r[28] r[24] r[27], .mul r[29] r[26] r[25],
   .add r[29] r[29] r[29], .sub r[28] r[28] r[29]]

def rejectOps : Ops := [.sub r[30] r[210] r[20], .const r[220] 0]

def checkText : Text := .ifPos r[28] (block rejectOps) .skip

def advanceOps : Ops :=
  [.mul r[24] r[26] r[21], .mul r[25] r[27] r[21],
   .add r[22] r[22] r[21], .add r[23] r[23] r[21], .sub r[20] r[20] r[21]]

def body : Text := .seq (block fetchOps) (.seq checkText (block advanceOps))

def text : Text := .seq (block initOps) (.whilePos r[20] body)

def program := GramRAM.code text

def ticks (n : ℕ) := 9 + (n * (14+3) + 3)

theorem rate (n : ℕ) : ticks n = 17*n + 12 := by unfold ticks; omega

theorem text_size : (lowered text).size = 30 := rfl
theorem program_length (pc : ℕ) : (program pc).length = 30 := GramRAM.code_length ..
theorem clean : coinFree (lowered text) = true := rfl

def writes : Finset ℕ := rg 20 11 ∪ {220,256}

theorem mem_writes {x : ℕ} :
    x ∈ writes ↔ (20 ≤ x ∧ x < 31) ∨ x = 220 ∨ x = 256 := by
  simp only [writes, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton]

/-- Every protected location survives every prefix with this frame. -/
theorem protected_words (fr : SameOutside writes s u) :
    u 210 = s 210 ∧ u 211 = s 211 ∧ (∀ r, 240 ≤ r → r ≤ 255 → u r = s r) ∧
      ∀ r, 257 ≤ r → u r = s r := by
  refine ⟨fr 210 (by decide), fr 211 (by decide), fun r _ _ => fr r ?_,
    fun r _ => fr r ?_⟩ <;> rw [mem_writes] <;> omega

/-- The caller supplies only the rank, the base and the physical cache. -/
structure Input (a : ℕ) (C : Cache n) (s : Memory) : Prop where
  count : s 210 = (n : ℤ)
  base : s 211 = (a : ℤ)
  cache : Materialized a C s

theorem Input.keep (h : Input a C s) (high : 257 ≤ a) (fr : SameOutside writes s u) :
    Input a C u := by
  obtain ⟨hn,ha,_,same⟩ := protected_words fr
  refine ⟨hn.trans h.count, ha.trans h.base, fun i j => (same _ ?_).trans (h.cache.entries i j),
    fun i => (same _ ?_).trans (h.cache.target i), fun i => (same _ ?_).trans (h.cache.diag i),
    fun i => (same _ ?_).trans (h.cache.prev i), (same _ ?_).trans h.cache.den,
    h.cache.positive⟩ <;>
    (try simp only [CacheRAM.denominator, predecessors, diagonals, targets]) <;>
      omega

/-- Only fields used in the test enter the data width. -/
structure Fits (w : ℕ) (C : Cache n) : Prop where
  diagonal : ∀ i, bits (diag C i) ≤ w
  before : ∀ i, bits (C.before i) ≤ w

theorem previous_bits {f : Fin n → ℤ} (h : ∀ i, bits (f i) ≤ w) (k : ℕ) :
    bits (previous f k) ≤ w := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    rw [previous]
    split
    · exact h _
    · exact Nat.zero_le _

theorem gap_bits (fit : Fits w C) (i : Fin n) : bits (gap C i) ≤ 2*w+2 := by
  have left := (bits_mul_bound _ _).trans
    (Nat.add_le_add (previous_bits fit.diagonal i.val) (fit.before i))
  have right := (bits_mul_bound _ _).trans
    (Nat.add_le_add (fit.diagonal i) (previous_bits fit.before i.val))
  rw [two_mul]
  exact bits_sub_bound _ _ (left.trans (Nat.le_succ _)) (bits_add_bound _ _ right right)

structure Layout (W : Window) (a n w : ℕ) : Prop where
  high : 257 ≤ a
  top : a + cells n ≤ W.hi
  width : 2*w+2 ≤ (W.env 0).width

theorem Layout.room (h : Layout W a n w) : 256 < W.hi := by
  have := h.high
  have := h.top
  omega

theorem Layout.count (h : Layout W a n w) : n ≤ W.hi := by
  have := h.top
  unfold cells at *
  omega

/-- The two cursors already point at the next row. -/
structure Cursor (a : ℕ) (C : Cache n) (l k : ℕ) (s : Memory) : Prop where
  left : s 20 = (k : ℤ)
  one : s 21 = 1
  ptrD : s 22 = ((diagonals a n + l : ℕ) : ℤ)
  ptrB : s 23 = ((predecessors a n + l : ℕ) : ℤ)
  oldD : s 24 = previous (diag C) l
  oldB : s 25 = previous C.before l

theorem Cursor.keep (h : Cursor a C l k s) (fr : ∀ x : ℕ, 20 ≤ x → x ≤ 25 → u x = s x) :
    Cursor a C l k u :=
  ⟨(fr 20 (by decide) (by decide)).trans h.left, (fr 21 (by decide) (by decide)).trans h.one,
   (fr 22 (by decide) (by decide)).trans h.ptrD, (fr 23 (by decide) (by decide)).trans h.ptrB,
   (fr 24 (by decide) (by decide)).trans h.oldD, (fr 25 (by decide) (by decide)).trans h.oldB⟩

/-- A zero flag has an actual witness, with no later violation in the prefix. -/
structure Verdict (C : Cache n) (l : ℕ) (s : Memory) : Prop where
  flag : s 220 = ((scan C l).toNat : ℤ)
  witness : scan C l = false → ∃ j : Fin n, j.val < l ∧ s 30 = (j.val : ℤ) ∧
    0 < gap C j ∧ ∀ i : Fin n, j.val < i.val → i.val < l → gap C i ≤ 0

theorem Verdict.keep (h : Verdict C l s) (idx : u 30 = s 30) (flag : u 220 = s 220) :
    Verdict C l u := by
  refine ⟨flag.trans h.flag, fun bad => ?_⟩
  rw [idx]
  exact h.witness bad

structure Tracking (a : ℕ) (C : Cache n) (k : ℕ) (s : Memory) : Prop where
  data : Input a C s
  cursor : Cursor a C (n-k) k s
  verdict : Verdict C (n-k) s

theorem Tracking.control (h : Tracking a C k s) (high : 257 ≤ a) :
    Tracking a C k (s.update ctl 1) := by
  have keep : ∀ x : ℕ, x < 256 → (s.update ctl 1) x = s x :=
    fun x hx => by simp [show ctl = 256 from rfl, Finsupp.update_apply, Nat.ne_of_lt hx]
  exact ⟨h.data.keep high ((SameOutside.refl _ s).update (by decide) 1),
    h.cursor.keep (fun x _ hx => keep x (by omega)),
    h.verdict.keep (keep 30 (by decide)) (keep 220 (by decide))⟩

#print axioms initOps
#print axioms fetchOps
#print axioms rejectOps
#print axioms checkText
#print axioms advanceOps
#print axioms body
#print axioms text
#print axioms program
#print axioms ticks
#print axioms writes
#print axioms rate
#print axioms clean
#print axioms text_size
#print axioms program_length
#print axioms protected_words
#print axioms gap_bits
#print axioms Tracking.control
end CVPRelease.AdjCheck
