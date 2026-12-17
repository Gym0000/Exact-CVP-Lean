import ExactCVP.ReleaseWriter
import ExactCVP.ReleaseBoolCall

/-!
# Streaming an integer array into a tagged buffer

Registers 202, 203, 204 are the source, field count and header address.
The loop carries the next source in 205, remaining count in 206 and next
tag address in 201. Registers 207 and 208 hold zero and one. Only the
writer needs to inspect a field's sign and magnitude.
-/

namespace CVPRelease.OutStream

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open CVPBase.Encoding Pilot.B

/-- Initialize every register read by the loop before its first assignment. -/
def setupOps : Ops :=
  [.const r[207] 0, .const r[208] 1, .add r[205] r[202] r[207],
   .add r[206] r[203] r[207], .add r[201] r[204] r[208]]

def successOps : Ops :=
  [.const r[209] 2, .store r[201] r[209], .add r[201] r[201] r[208]]

/-- Load a signed word and advance both loop registers before calling the writer. -/
def fetchOps : Ops :=
  [.load r[200] r[205], .add r[205] r[205] r[208], .sub r[206] r[206] r[208]]

def body : Text := .seq (block fetchOps) Writer.writer

def fields : Text := .whilePos r[206] body

/-- The tag count is the one-past cursor minus one minus the header address. -/
def finishOps : Ops :=
  [.sub r[209] r[201] r[208], .sub r[209] r[209] r[204], .store r[204] r[209]]

def mark (reply : Bool) : Text := if reply then block successOps else .skip

/-- A compile-time choice of two closed texts. Neither depends on the data or bounds. -/
def encoder (reply : Bool) : Text :=
  .seq (block setupOps) (.seq (mark reply) (.seq fields (block finishOps)))

def stream : Text := encoder false
def answer : Text := encoder true

/-- A failure needs only the destination register. Its tag and length are both one. -/
def failureOps : Ops :=
  [.const r[208] 1, .add r[201] r[204] r[208], .store r[201] r[208],
   .add r[201] r[201] r[208], .store r[204] r[208]]

def failure : Text := block failureOps

def lead (reply : Bool) : List Bool := if reply then [true] else []

def message (reply : Bool) (xs : List ℤ) := lead reply ++ encode xs

/-- Total reserved words, including the header and any status tag. -/
def capacity (reply : Bool) (n k : ℕ) := 1 + (lead reply).length + (2*k+2)*n

/-- Exact loop cost, with a final failed test and forward transfer. -/
def loopCost : List ℤ → ℕ
  | [] => 3
  | z :: zs => 1 + (3 + Writer.ticks (bits z)) + 2 + loopCost zs

def cost (reply : Bool) (xs : List ℤ) :=
  5 + (3 * (lead reply).length + (loopCost xs + 3))

def ticks (reply : Bool) (n k : ℕ) := 11 + 3 * (lead reply).length + n * (26 + 15*k)

theorem encoder_coinFree (reply : Bool) : coinFree (lowered (encoder reply)) = true := by
  cases reply <;> rfl

theorem failure_coinFree : coinFree (lowered failure) = true := rfl

theorem encoder_size (reply : Bool) :
    (lowered (encoder reply)).size = 51 + 3 * (lead reply).length := by
  cases reply <;> rfl

theorem failure_size : (lowered failure).size = 5 := rfl

/-- Widths are a proof parameter only. -/
def Widths (xs : List ℤ) (k : ℕ) : Prop := ∀ z ∈ xs, bits z ≤ k

variable {xs : List ℤ} {k : ℕ} {reply : Bool}

theorem widths_cons {z : ℤ} : Widths (z :: xs) k ↔ bits z ≤ k ∧ Widths xs k := by
  simp [Widths]

theorem length_cons (z : ℤ) (zs : List ℤ) :
    (encode (z :: zs)).length = (Signed.ofInt z).wire.length + (encode zs).length :=
  List.length_append

theorem Widths.length (h : Widths xs k) : (encode xs).length ≤ (2*k+2)*xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons z zs ih =>
    obtain ⟨hz, tail⟩ := widths_cons.mp h
    rw [length_cons, Writer.field_length, List.length_cons, Nat.mul_succ]
    have := ih tail
    omega

theorem Widths.fits (h : Widths xs k) (reply : Bool) :
    1 + (message reply xs).length ≤ capacity reply xs.length k := by
  rw [message, List.length_append, capacity, ← Nat.add_assoc]
  exact Nat.add_le_add_left h.length _

theorem Widths.loop_bound (h : Widths xs k) :
    loopCost xs ≤ 3 + xs.length * (26 + 15*k) := by
  induction xs with
  | nil => simp [loopCost]
  | cons z zs ih =>
    obtain ⟨hz, tail⟩ := widths_cons.mp h
    have := ih tail
    rw [loopCost, Writer.ticks, List.length_cons, Nat.succ_mul zs.length]
    omega

theorem Widths.cost_le (h : Widths xs k) (reply : Bool) :
    cost reply xs ≤ ticks reply xs.length k := by
  unfold cost ticks
  have := h.loop_bound
  omega

theorem ticks_linear (reply : Bool) (n k : ℕ) :
    ticks reply n k ≤ 14 + 26 * (n * (k+1)) := by
  have hl : (lead reply).length ≤ 1 := by cases reply <;> decide
  have hm := Nat.mul_le_mul_left n (show 26 + 15*k ≤ 26 * (k+1) by omega)
  rw [Nat.mul_left_comm n 26] at hm
  unfold ticks
  omega

/-- The complete register footprint is smaller than the caller's allowance. -/
def scratch : Finset ℕ := Writer.scratch ∪ {200, 201} ∪ rg 205 5

def writes (q d : ℕ) : Finset ℕ := scratch ∪ rg q d

theorem mem_scratch {i : ℕ} :
    i ∈ scratch ↔ (20 ≤ i ∧ i < 28) ∨ i = 256 ∨ i = 200 ∨ i = 201 ∨ (205 ≤ i ∧ i < 210) := by
  simp only [scratch, Finset.mem_union, Writer.mem_scratch, Finset.mem_insert,
    Finset.mem_singleton, mem_rg, or_assoc]

theorem mem_writes {i q d : ℕ} :
    i ∈ writes q d ↔ i ∈ scratch ∨ (q ≤ i ∧ i < q+d) := by
  rw [writes, Finset.mem_union, mem_rg]

theorem ctl_mem (q d : ℕ) : ctl ∈ writes q d := by
  change 256 ∈ _
  simp [mem_writes, mem_scratch]

theorem scratch_subset (q d : ℕ) : scratch ⊆ writes q d := Finset.subset_union_left

theorem writes_subset {q d p l : ℕ} (lo : p ≤ q) (hi : q+d ≤ p+l) :
    writes q d ⊆ writes p l := Finset.union_subset_union (Finset.Subset.refl _) (rg_subset lo hi)

theorem writer_subset (q d : ℕ) : Writer.writes q d ⊆ writes q d := by
  intro i hi
  rw [Writer.mem_writes] at hi
  rw [mem_writes, mem_scratch]
  omega

/-- Inputs in the caller's memory. Every other cell can hold arbitrary integers. -/
structure Input (m : Memory) (a p : ℕ) (xs : List ℤ) : Prop where
  base : m 202 = (a : ℤ)
  count : m 203 = (xs.length : ℤ)
  dest : m 204 = (p : ℤ)
  data : WordsAt m a xs

/-- Source and full reservation, both half-open. Empty sources occupy no cells. -/
structure Layout (w : Window) (reply : Bool) (a p n k : ℕ) : Prop where
  srcLow : 257 < a
  dstLow : 257 < p
  srcHi : a + n ≤ w.hi
  dstHi : p + capacity reply n k ≤ w.hi
  separate : Disjoint (rg a n) (rg p (capacity reply n k))

/-- The caller sees the exact extent of the completed buffer. -/
structure Result (m : Memory) (p : ℕ) (bs : List Bool) (u : Memory) : Prop where
  low : 257 < p
  header : u p = (bs.length : ℤ)
  tags : Tagged u (p+1) bs
  cursor : u 201 = ((p+1+bs.length : ℕ) : ℤ)
  frame : SameOutside (writes p (1+bs.length)) m u

end CVPRelease.OutStream

#print axioms CVPRelease.OutStream.stream
#print axioms CVPRelease.OutStream.answer
#print axioms CVPRelease.OutStream.failure
#print axioms CVPRelease.OutStream.encoder_coinFree
#print axioms CVPRelease.OutStream.ticks_linear
#print axioms CVPRelease.OutStream.Widths.cost_le
