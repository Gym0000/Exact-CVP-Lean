import ExactCVP.ReleaseNetTape
import ExactCVP.ReleaseTapeRAM
import ExactCVP.ReleaseDraw
import ExactCVP.ReleasePickTicket

/-!
# Fixed deterministic front end for a movement draw

The bin counter and the two dyadic translations are physical loops. The
descriptor in 200–201 always refers to the original tape. A bad bin exits
before the first load from the offset, sign or magnitude blocks.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.NetFront
open NetTape (Bits Tape binBits unpack)

/-- Set up the binary length counter from the height. -/
def seed : Ops := [.const r[20] 0, .add r[20] r[211] r[20]]

def start : Ops :=
  [.const r[22] 0, .add r[213] r[21] r[22], .add r[201] r[21] r[22],
   .add r[200] r[212] r[22]]

def countText : Text := .seq (block seed) (.seq Setup.sizeText (block start))

def nextBin : Ops := [.add r[214] r[20] r[22], .add r[200] r[21] r[22]]

def binsText : Text := .seq Draw.packText (.seq (block nextBin) Draw.packText)

/-- Positive differences mean that the corresponding bin is in range. -/
def compareBins : Ops :=
  [.add r[215] r[20] r[22], .add r[24] r[211] r[23],
   .sub r[202] r[24] r[214], .sub r[203] r[24] r[20],
   .const r[220] 0, .const r[221] 0, .const r[222] 0]

/-- The second packer's cursor points to the whole offset block. The
residue starts after its reserved width, even on a shorter selected prefix. -/
def layout : Ops :=
  [.add r[200] r[21] r[22], .const r[24] 16, .add r[201] r[214] r[24],
   .add r[24] r[211] r[24], .add r[223] r[21] r[24],
   .add r[24] r[24] r[23], .mul r[224] r[210] r[24]]

def header : Text :=
  .seq (.seq countText binsText) (.seq (block compareBins) (block layout))

def exponent : Ops := [.const r[20] 0, .add r[20] r[201] r[20]]
def savePower : Ops := [.const r[22] 0, .add r[204] r[21] r[22]]
def translate : Ops := [.add r[20] r[204] r[20]]

/-- Given a pointer and width k, return two to the k plus the packed prefix. -/
def candidateText : Text :=
  .seq (.seq (block exponent) Setup.powText)
    (.seq (block savePower) (.seq Draw.packText (block translate)))

def toSign : Ops := [.add r[221] r[20] r[22], .add r[200] r[223] r[224]]

def readSign : Ops :=
  [.load r[205] r[200], .add r[200] r[200] r[23], .add r[201] r[215] r[22]]

/-- The two possible sign tags are 1 and 2, so their factors are 3 minus twice the tag. -/
def publish : Ops :=
  [.const r[220] 1, .const r[24] 3, .sub r[24] r[24] r[205],
   .sub r[24] r[24] r[205], .mul r[222] r[24] r[20]]

def activeText : Text :=
  .seq (.seq candidateText (block toSign))
    (.seq (block readSign) (.seq candidateText (block publish)))

def guardText : Text := .ifPos r[202] (.ifPos r[203] activeText .skip) .skip

/-- One returning image, independent of n, height, tape address and contents. -/
def frontText : Text := .seq header guardText

theorem text_size : (lowered frontText).size = 136 := rfl
theorem clean : coinFree (lowered frontText) = true := rfl

def candidateWrites : Finset ℕ := insert 204 Draw.writes
def activeWrites : Finset ℕ := Draw.writes ∪ rg 200 6 ∪ rg 220 3
def writes : Finset ℕ := activeWrites ∪ rg 213 3 ∪ rg 223 2

@[simp] theorem mem_candidateWrites {a : ℕ} :
    a ∈ candidateWrites ↔ a = 204 ∨ a = 256 ∨ 20 ≤ a ∧ a < 25 := by
  simp only [candidateWrites, Draw.writes, Finset.mem_insert, Finset.mem_singleton]
  omega

@[simp] theorem mem_activeWrites {a : ℕ} :
    a ∈ activeWrites ↔ a = 256 ∨ 20 ≤ a ∧ a < 25 ∨ 200 ≤ a ∧ a < 206 ∨
      220 ≤ a ∧ a < 223 := by
  simp only [activeWrites, Draw.writes, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, mem_rg]
  omega

@[simp] theorem mem_writes {a : ℕ} :
    a ∈ writes ↔ a = 256 ∨ 20 ≤ a ∧ a < 25 ∨ 200 ≤ a ∧ a < 206 ∨
      213 ≤ a ∧ a < 216 ∨ 220 ≤ a ∧ a < 225 := by
  simp only [writes, Finset.mem_union, mem_activeWrites, mem_rg]
  omega

theorem draw_sub : Draw.writes ⊆ candidateWrites := Finset.subset_insert ..
theorem counter_sub : Setup.loopWrites ⊆ candidateWrites := by
  intro a ha
  simp only [Setup.loopWrites, Finset.mem_insert, Finset.mem_singleton] at ha
  rw [mem_candidateWrites]
  omega

theorem candidate_sub : candidateWrites ⊆ activeWrites := by
  intro a ha
  rw [mem_candidateWrites] at ha
  rw [mem_activeWrites]
  omega

theorem active_sub : activeWrites ⊆ writes :=
  Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left

theorem draw_writes : Draw.writes ⊆ writes :=
  draw_sub.trans (candidate_sub.trans active_sub)

theorem ctrl_mem : ctl ∈ activeWrites := mem_activeWrites.mpr (.inl rfl)

theorem writes_card : writes.card = 20 := by decide

/-- The only input words are n, H and the tape pointer. -/
structure Entry (m : LinftySVP.Algorithm.Memory) (p : ℕ) {n H : ℕ} (x : Tape n H) : Prop where
  rank : m 210 = (n : ℤ)
  height : m 211 = (H : ℤ)
  base : m 212 = (p : ℤ)
  tape : TapeRAM.Resident m p x

/-- Exactly the separation of the occupied tape cells from the write set. -/
structure Bounds (w : Window) (p n H : ℕ) : Prop where
  room : 256 < w.hi
  away : ∀ j < NetTape.length n H, p+j ∉ writes
  fit : p + NetTape.length n H ≤ w.hi
  wide : H + 17 ≤ w.width

def window (p n H : ℕ) : Window :=
  ⟨258, max 258 (p + NetTape.length n H), H + 17, by decide⟩

variable {w : Window} {m z : LinftySVP.Algorithm.Memory} {p n H : ℕ} {x : Tape n H}

theorem window_bounds (away : ∀ j < NetTape.length n H, p+j ∉ writes) :
    Bounds (window p n H) p n H :=
  ⟨lt_of_lt_of_le (by decide : 256 < 258) (le_max_left ..), away, le_max_right .., le_rfl⟩

theorem high_away (high : 256 < p) : ∀ j < NetTape.length n H, p+j ∉ writes := by
  intro j _
  rw [mem_writes]
  omega

theorem Entry.frame (e : Entry m p x) (b : Bounds w p n H) (fr : SameOutside writes m z) :
    Entry z p x :=
  ⟨(fr 210 (by simp)).trans e.rank, (fr 211 (by simp)).trans e.height,
   (fr 212 (by simp)).trans e.base, fun i => (fr _ (b.away _ i.isLt)).trans (e.tape i)⟩

theorem size_eq (H : ℕ) : H.size = binBits H := by
  simpa [NetTape.binBits] using PickTicket.size_pred (Nat.succ_pos H)

theorem bin_le (H : ℕ) : binBits H ≤ H := (size_eq H).symm.trans_le (Setup.size_self _)

#print axioms frontText
#print axioms clean
#print axioms text_size
#print axioms Entry.frame
end CVPRelease.NetFront
