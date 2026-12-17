import ExactCVP.ReleaseOutStream

/-!
# Moving a resident reply into the public RAM buffer

The high loop counts down from the header. It never consults 204 again once
it has saved the base in 0. The compiler uses 256 for transfers, so the loop
can temporarily destroy tag 256. After its last transfer we reload that tag
when present. Every subsequent test then succeeds, avoiding another transfer.
The remaining loads replace their own temporary registers, ending at 0.
-/

namespace CVPRelease.PublicCopy

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

/-- Keep the pointer in 0, the length in 1, the signed guard in 2 and the
current destination in 3. Register 4 first becomes live inside the loop. -/
def startOps : Ops :=
  [.const r[0] 0, .add r[0] r[204] r[0], .load r[1] r[0],
   .const r[2] 4, .sub r[2] r[1] r[2], .load r[3] r[0]]

def highOps : Ops :=
  [.add r[4] r[0] r[3], .load r[4] r[4], .store r[3] r[4],
   .const r[4] 1, .sub r[3] r[3] r[4], .sub r[2] r[2] r[4]]

def high : Text := .whilePos r[2] (block highOps)

/-- A signed strict test of `L > threshold`, with no speculative load. -/
def testOps (r : Fin 256) (threshold : ℕ) : Ops :=
  [.const r threshold, .sub r r[1] r]

def repairOps : Ops :=
  [.const r[2] 256, .add r[3] r[0] r[2], .load r[3] r[3], .store r[2] r[3]]

def repair : Text :=
  .seq (block (testOps r[2] 255)) (.ifPos r[2] (block repairOps) .skip)

/-- The destination register doubles as a source pointer. -/
def slotOps (r : Fin 256) : Ops :=
  [.const r r.val, .add r r[0] r, .load r r]

def slot (r : Fin 256) : Text := .ifPos r (block (slotOps r)) .skip

def guarded (r : Fin 256) : Text := .seq (block (testOps r (r.val-1))) (slot r)

def last : Text := .seq (slot r[1]) (.atom (.load r[0] r[0]))

def low : Text := .seq (guarded r[4]) (.seq (guarded r[3]) (.seq (guarded r[2]) last))

/-- Fixed returning text, independent of length, values, placement and budgets. -/
def copy : Text := .seq (block startOps) (.seq high (.seq repair low))

/-- The extra instruction stops the entire host, even in the middle of a program. -/
def code (pc : ℕ) : Program := fragment ctl (lowered copy) pc ++ [.halt]

theorem copy_clean : coinFree (lowered copy) = true := rfl

theorem copy_size : (lowered copy).size = 57 := rfl

theorem code_length (pc : ℕ) : (code pc).length = 58 := by
  rw [code, List.length_append, fragment_length, copy_size]
  rfl

/-- Each true branch pays for the test and three loads or setup instructions.
A failed test pays instead for the two instructions of the exit transfer. -/
def slotTicks (L i : ℕ) : ℕ := if i ≤ L then 4 else 3

def repairTicks (L : ℕ) : ℕ := 2 + if 256 ≤ L then 5 else 3

def lowTicks (L : ℕ) : ℕ :=
  (2 + slotTicks L 4) + ((2 + slotTicks L 3) + ((2 + slotTicks L 2) + (slotTicks L 1 + 1)))

/-- Exact instruction count up to the live return, excluding halt. -/
def ticks (L : ℕ) : ℕ := 6 + ((9 * (L-4) + 3) + (repairTicks L + lowTicks L))

theorem ticks_linear (L : ℕ) : ticks L + 1 ≤ 9*L + 40 := by
  unfold ticks repairTicks lowTicks slotTicks
  split_ifs <;> omega

/-- Only the low five words and the structured control word can be written
outside the output. For long messages these too are part of the output. -/
def writes (L : ℕ) : Finset ℕ := Finset.range (max 4 L + 1) ∪ {ctl}

theorem mem_writes {i L : ℕ} : i ∈ writes L ↔ i ≤ 4 ∨ i ≤ L ∨ i = 256 := by
  simp only [writes, Finset.mem_union, Finset.mem_range, Finset.mem_singleton,
    show ctl = 256 from rfl]
  omega

theorem control_mem (L : ℕ) : ctl ∈ writes L := Finset.mem_union_right _ (by simp)

/-- The high endpoint excludes even the very first word after the payload. -/
def window (p L : ℕ) : Window := ⟨258, p+L+1, 0, by decide⟩

structure Layout (w : Window) (p L : ℕ) : Prop where
  above : 257 < p
  separate : L+1 ≤ p
  fits : p+L+1 ≤ w.hi

variable {w : Window} {p L i : ℕ} {m : Memory} {bs : List Bool}

theorem Layout.room (h : Layout w p L) : ctl < w.hi := by
  change 256 < w.hi
  have := h.above
  have := h.fits
  omega

theorem Layout.outside (h : Layout w p L) (hi : p ≤ i) : i ∉ writes L := by
  rw [mem_writes]
  have := h.above
  have := h.separate
  omega

/-- Exact word equality only where the buffer declares a word. -/
def Slice (p : ℕ) (bs : List Bool) (m : Memory) : Prop :=
  ∀ i ≤ bs.length, m (p+i) = loadBits bs i

theorem slice_of_stores (h : Spec.Stores (OutStream.bufferView p m) bs) : Slice p bs m := by
  intro i hi
  have eq := Heap.loadBits_readBits h.1 i
  rw [h.2, Wire.stores_length h, ite_eq_left hi, OutStream.bufferView_read] at eq
  exact eq.symm

theorem Slice.header (h : Slice p bs m) : m p = (bs.length : ℤ) := by
  simpa only [Nat.add_zero, loadBits_header] using h 0 (Nat.zero_le _)

theorem Slice.keep {u : Memory} (src : Slice p bs m) (h : Layout w p bs.length)
    (fr : SameOutside (writes bs.length) m u) : Slice p bs u :=
  fun i hi => (fr _ (h.outside (Nat.le_add_right ..))).trans (src i hi)

theorem stores_of_words (out : ∀ i ≤ bs.length, m i = loadBits bs i) : Spec.Stores m bs := by
  have head : m 0 = (bs.length : ℤ) := (out 0 (Nat.zero_le _)).trans (loadBits_header _)
  constructor
  · rw [WellFormedBuffer, head, Int.toNat_natCast]
    refine ⟨Int.natCast_nonneg _, fun i => ?_⟩
    rw [out _ (by omega), loadBits_bit]
    split <;> simp
  · rw [readBits, head, Int.toNat_natCast]
    refine Eq.trans ?_ (List.ofFn_get bs)
    apply congrArg List.ofFn
    funext i
    rw [out _ (by omega), loadBits_bit, List.get_eq_getElem]
    cases bs[i] <;> decide

end CVPRelease.PublicCopy

#print axioms CVPRelease.PublicCopy.copy
#print axioms CVPRelease.PublicCopy.code
#print axioms CVPRelease.PublicCopy.slice_of_stores
#print axioms CVPRelease.PublicCopy.stores_of_words
