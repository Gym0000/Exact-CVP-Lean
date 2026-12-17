import ExactCVP.ReleaseParseScan
import ExactCVP.ReleaseParseBranch

/-!
# One structured text with a caller-selected destination

Cell 7 holds the destination. Cells 0 and 1 hold the length and source.
The compiler's control cell 256 is explicit here. Both arrays may be
anywhere above it, in either order. Use the raw image for the low table
at 30 when cell 256 is unavailable.
-/

namespace CVPRelease.Parse.Dynamic

open LinftySVP.Algorithm (Program Memory bits)
open LinftySVP.Algorithm.Structured (SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib (WordsAt rg apart)
open RSA.RAM.Lib.Compose
open CVPBase.IntegerStream (Slice)

/-- Initialize the empty unary prefix and the success bit. -/
def seedOps : Ops :=
  [.const ⟨3, by decide⟩ 1,
   .const ⟨4, by decide⟩ 0,
   .const ⟨5, by decide⟩ 0,
   .const ⟨8, by decide⟩ 1,
   .const ⟨9, by decide⟩ 1,
   .const ⟨11, by decide⟩ 0]

/-- Read and untag a bit, advance the source, and decrement the length. -/
def getOps : Ops := [.load ⟨2, by decide⟩ ⟨1, by decide⟩,
   .sub ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨8, by decide⟩,
   .add ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨8, by decide⟩,
   .sub ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨8, by decide⟩]

/-- In header mode the accumulator in 5 is zero, so the add copies the bit. -/
def unaryOps : Ops := [.const ⟨9, by decide⟩ 0,
   .add ⟨4, by decide⟩ ⟨4, by decide⟩ ⟨2, by decide⟩,
   .add ⟨3, by decide⟩ ⟨2, by decide⟩ ⟨5, by decide⟩]

def digitOps : Ops := [.add ⟨5, by decide⟩ ⟨5, by decide⟩ ⟨5, by decide⟩,
   .add ⟨5, by decide⟩ ⟨5, by decide⟩ ⟨2, by decide⟩,
   .sub ⟨4, by decide⟩ ⟨4, by decide⟩ ⟨8, by decide⟩]

/-- Turn the sign into 1 or -1. Only this arm commits a word. -/
def signOps : Ops :=
  [.add ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩,
   .sub ⟨2, by decide⟩ ⟨8, by decide⟩ ⟨2, by decide⟩,
   .mul ⟨5, by decide⟩ ⟨5, by decide⟩ ⟨2, by decide⟩,
   .store ⟨7, by decide⟩ ⟨5, by decide⟩,
   .add ⟨7, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩,
   .add ⟨11, by decide⟩ ⟨11, by decide⟩ ⟨8, by decide⟩,
   .const ⟨3, by decide⟩ 1,
   .const ⟨9, by decide⟩ 1,
   .const ⟨5, by decide⟩ 0]

def payloadText : Text := .ifPos ⟨4, by decide⟩ (block digitOps) (block signOps)

def dispatch : Text := .ifPos ⟨3, by decide⟩ (block unaryOps) payloadText

def body : Text := .seq (block getOps) dispatch

def text : Text := .seq (block seedOps) (.whilePos ⟨0, by decide⟩ body)

def image (e : ℕ) : Program := fragment ctl (lowered text) e

theorem clean : RSA.Machine.Primitives.coinFree (lowered text) = true := rfl

@[simp] theorem text_size : (lowered text).size = 36 := rfl

@[simp] theorem image_length (e : ℕ) : (image e).length = 36 := by simp [image]

/-- Exclusive address bounds. No contents of an unused cell are prescribed. -/
structure Layout (d a L F : ℕ) : Prop where
  dst : 257 ≤ d
  src : 257 ≤ a
  output : d + L ≤ F
  input : a + L ≤ F
  sep : apart d L a L

/-- Actual writes of the dispatch arms and their compiler-generated transfers. -/
def arms (d N : ℕ) : Finset ℕ := Finset.Ico 2 12 ∪ {ctl} ∪ rg d N

/-- Full footprint with an output interval of N committed cells. -/
def domain (d N : ℕ) : Finset ℕ := Finset.range 12 ∪ {ctl} ∪ rg d N

@[simp] theorem mem_arms {i d N : ℕ} :
    i ∈ arms d N ↔ (2 ≤ i ∧ i < 12 ∨ i = 256) ∨ d ≤ i ∧ i < d + N := by
  simp [arms, show ctl = 256 from rfl]
  tauto

@[simp] theorem mem_domain {i d N : ℕ} :
    i ∈ domain d N ↔ (i < 12 ∨ i = 256) ∨ d ≤ i ∧ i < d + N := by
  simp [domain, show ctl = 256 from rfl]
  tauto

/-- Register interpretation independent of the remaining source interval. -/
structure Holds (d : ℕ) (q : Scan) (m : Memory) : Prop where
  unit : m 8 = 1
  mode : m 3 = q.phase.header
  left : m 4 = ↑q.phase.count
  acc : m 5 = q.phase.acc
  flag : m 9 = q.phase.clean
  dst : m 7 = ↑(d + q.out.length)
  count : m 11 = ↑q.out.length
  table : WordsAt m d q.out

variable {m v : Memory} {d a L N F p : ℕ} {q : Scan} {b : Bool} {bs : List Bool}

theorem Layout.room (h : Layout d a L F) : ctl < (window F L).hi := by
  change 256 < F
  have := h.src
  have := h.input
  omega

theorem domain_ctrl (d N : ℕ) : ctl ∈ domain d N := by simp [show ctl = 256 from rfl]

theorem arms_ctrl (d N : ℕ) : ctl ∈ arms d N := by simp [show ctl = 256 from rfl]

theorem arms_sub (d N : ℕ) : arms d N ⊆ domain d N := by
  intro i hi
  rw [mem_arms] at hi
  rw [mem_domain]
  omega

theorem Holds.control (h : Holds d q m) (lo : 257 ≤ d) : Holds d q (m.update ctl 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i => ?_⟩
  all_goals
    simp [Finsupp.update_apply, show ctl = 256 from rfl, h.unit, h.mode, h.left, h.acc,
      h.flag, h.dst, h.count]
  rw [ite_eq_right (by omega)]
  exact h.table i

theorem Holds.get_frame (h : Holds d q m) (lo : 257 ≤ d)
    (fr : SameOutside (Finset.range 3) m v) : Holds d q v :=
  ⟨(fr _ (by simp)).trans h.unit, (fr _ (by simp)).trans h.mode,
    (fr _ (by simp)).trans h.left, (fr _ (by simp)).trans h.acc,
    (fr _ (by simp)).trans h.flag, (fr _ (by simp)).trans h.dst,
    (fr _ (by simp)).trans h.count, fun i => (fr _ (by simp; omega)).trans (h.table i)⟩

theorem Layout.keep (layout : Layout d a L F) (fit : N ≤ L) (raw : Slice m a bs)
    (len : bs.length = L) (fr : SameOutside (domain d N) m v) : Slice v a bs := by
  intro i hi
  have := layout.src
  have sep := layout.sep
  unfold apart at sep
  exact (fr _ (by rw [mem_domain]; omega)).trans (raw i hi)

theorem seed_run (layout : Layout d a L F) (dst : m 7 = ↑d) :
    Runs (window F L) (block seedOps) m 6 (Finset.Ico 3 12) (Holds d start) := by
  let w := window F L
  have room : 256 < w.hi := layout.room
  have one : bits 1 ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have zero : bits 0 = 0 := rfl
  apply Runs.block seedOps
  · change safeBlock w seedOps m
    simp [seedOps, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.instruction, memoryAddresses, operands]
    (repeat' apply And.intro) <;> omega
  · simp [seedOps, writesIn, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.writeAddress]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, wordsAt_nil _ _⟩
    all_goals
      simp [seedOps, start, Phase.header, Phase.count, Phase.acc, Phase.clean, evalBlock,
        LinftySVP.Algorithm.Structured.Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
        Finsupp.update_apply, dst]

/-- Only the next cell is read. The bound is on that address and the actual
tag, regardless of the width of the cell beyond the end of the buffer. -/
theorem get_run (layout : Layout d a L F) (hi : p < F) (short : bs.length + 1 ≤ L)
    (unit : m 8 = 1) (ptr : m 1 = ↑p) (remaining : m 0 = ↑(bs.length + 1))
    (tag : m p = if b then 2 else 1) :
    Runs (window F L) (block getOps) m 4 (Finset.range 3)
      (fun v => v 2 = digit b ∧ v 1 = ↑(p + 1) ∧ v 0 = ↑bs.length) := by
  let w := window F L
  have room : 256 < w.hi := layout.room
  have limit : L ≤ w.hi := (Nat.le_add_left ..).trans layout.input
  have source : p < w.hi := hi
  have word : LinftySVP.Algorithm.addressBits p ≤ (w.env 0).width :=
    address_word (w := w) source.le
  have count : bits ((bs.length : ℤ) + 1) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (short.trans limit)
  have one : bits 1 ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have two : bits 2 ≤ (w.env 0).width := address_word (i := 2) (by omega)
  apply Runs.block getOps
  · change safeBlock w getOps m
    cases b <;>
      simp [getOps, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower,
        LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval,
        memoryAddresses, operands, Finsupp.update_apply, ptr, unit, tag, remaining] <;>
      (repeat' apply And.intro) <;> omega
  · simp [getOps, writesIn, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.writeAddress]
  · cases b <;>
      simp [getOps, evalBlock, LinftySVP.Algorithm.Structured.Named.Op.lower,
        LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply, ptr, unit, tag,
        remaining, digit]

end CVPRelease.Parse.Dynamic

#print axioms CVPRelease.Parse.Dynamic.text
#print axioms CVPRelease.Parse.Dynamic.image
#print axioms CVPRelease.Parse.Dynamic.seed_run
#print axioms CVPRelease.Parse.Dynamic.get_run
