import ExactCVP.ReleaseBatchSetupLayout

/-! A single fixed image for all ranks, scales and original dimensions. -/
namespace CVPRelease.BatchSetup

open LinftySVP.Algorithm (Program)
open LinftySVP.Algorithm.Structured (At fragment fragment_length fragment_seq)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

/-- Calculate the identity base and the shot count consumed by the unit writer. -/
def beginOps : Ops :=
  [.const ⟨222, by decide⟩ 0,
   .const ⟨126, by decide⟩ 3,
   .add ⟨126, by decide⟩ ⟨240, by decide⟩ ⟨126, by decide⟩,
   .add ⟨211, by decide⟩ ⟨231, by decide⟩ ⟨222, by decide⟩,
   .add ⟨214, by decide⟩ ⟨239, by decide⟩ ⟨230, by decide⟩,
   .add ⟨214, by decide⟩ ⟨214, by decide⟩ ⟨231, by decide⟩,
   .add ⟨214, by decide⟩ ⟨214, by decide⟩ ⟨126, by decide⟩]

/-- Use the count returned in 215 to skip the entire coefficient array. -/
def linkOps : Ops :=
  [.add ⟨233, by decide⟩ ⟨214, by decide⟩ ⟨222, by decide⟩,
   .add ⟨226, by decide⟩ ⟨214, by decide⟩ ⟨222, by decide⟩,
   .mul ⟨234, by decide⟩ ⟨215, by decide⟩ ⟨231, by decide⟩,
   .add ⟨234, by decide⟩ ⟨214, by decide⟩ ⟨234, by decide⟩,
   .mul ⟨204, by decide⟩ ⟨230, by decide⟩ ⟨231, by decide⟩,
   .add ⟨204, by decide⟩ ⟨204, by decide⟩ ⟨204, by decide⟩,
   .const ⟨203, by decide⟩ 2,
   .add ⟨204, by decide⟩ ⟨203, by decide⟩ ⟨204, by decide⟩,
   .add ⟨204, by decide⟩ ⟨234, by decide⟩ ⟨204, by decide⟩]

/-- The prologue saved zero and the coefficient address in 16 and 17.
Leave 216 at the output header. The score destination lives in 218. -/
def selectOps : Ops :=
  [.add ⟨210, by decide⟩ ⟨230, by decide⟩ ⟨16, by decide⟩,
   .add ⟨211, by decide⟩ ⟨231, by decide⟩ ⟨16, by decide⟩,
   .add ⟨212, by decide⟩ ⟨232, by decide⟩ ⟨16, by decide⟩,
   .add ⟨213, by decide⟩ ⟨239, by decide⟩ ⟨16, by decide⟩,
   .add ⟨214, by decide⟩ ⟨17, by decide⟩ ⟨16, by decide⟩,
   .add ⟨218, by decide⟩ ⟨239, by decide⟩ ⟨230, by decide⟩,
   .const ⟨219, by decide⟩ 3,
   .add ⟨219, by decide⟩ ⟨240, by decide⟩ ⟨219, by decide⟩]

/-- Set the live loop counter and first reply pointer, and allocate both
completion addresses from the frontier computed by the prologue. -/
def launchOps : Ops :=
  [.add ⟨125, by decide⟩ ⟨219, by decide⟩ ⟨16, by decide⟩,
   .mul ⟨126, by decide⟩ ⟨211, by decide⟩ ⟨211, by decide⟩,
   .add ⟨126, by decide⟩ ⟨214, by decide⟩ ⟨126, by decide⟩,
   .add ⟨51, by decide⟩ ⟨220, by decide⟩ ⟨16, by decide⟩,
   .add ⟨52, by decide⟩ ⟨220, by decide⟩ ⟨211, by decide⟩]

def prepare : Text := .seq (.seq (block beginOps) ShortestRAM.unitsText) (block linkOps)
def finish : Text := .seq (block selectOps) (block launchOps)
def text : Text := .seq (.seq prepare Issued.text) finish
def program (pc : ℕ) : Program := fragment ctl (lowered text) pc

def beginWrites : Finset ℕ := {222,126,211,214}
def linkWrites : Finset ℕ := {233,226,234,204,203}
def selectWrites : Finset ℕ := {210,211,212,213,214,218,219}
def launchWrites : Finset ℕ := {125,126,51,52}
def prepareWrites (free m r n : ℕ) :=
  (beginWrites ∪ ShortestRAM.unitsWrites (a free m r n) r) ∪ linkWrites
def finishWrites := selectWrites ∪ launchWrites
def wireWrites (free m r n l : ℕ) :=
  QueryRAM.wireWrites (fields free m r n) (p free m r n) m r l ∪ Issued.changes
def writes (free m r n l : ℕ) :=
  (prepareWrites free m r n ∪ wireWrites free m r n l) ∪ finishWrites

def prepareTicks (r : ℕ) := 7 + ShortestRAM.unitsTicks r + 9
def ticks (m r b : ℕ) := prepareTicks r + (QueryRAM.wireTicks m r b + 12) + 13

theorem deterministic : RSA.Machine.Primitives.coinFree (lowered text) = true := rfl
theorem prepare_size : (lowered prepare).size = 33 := rfl
theorem size : (lowered text).size = 183 := rfl
theorem length (pc : ℕ) : (program pc).length = 183 := by
  rw [program, fragment_length, size]

/-- The next instruction after the last addition belongs to the caller. -/
theorem image (pc : ℕ) : program pc =
    (fragment ctl (lowered prepare) pc ++
      (QueryRAM.wireCode (pc+33) ++ Issued.setup (pc+158))) ++
      fragment ctl (lowered finish) (pc+170) := by
  unfold program text Issued.text QueryRAM.wireCode Issued.setup
  change fragment ctl (.seq (.seq (lowered prepare)
    (.seq (lowered QueryRAM.wireText) (lowered Issued.prologue))) (lowered finish)) pc = _
  rw [fragment_seq, fragment_seq, fragment_seq]
  rfl

theorem embedded (before after : Program) :
    At (before ++ program before.length ++ after) before.length (program before.length) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

#print axioms beginOps
#print axioms linkOps
#print axioms selectOps
#print axioms launchOps
#print axioms prepare
#print axioms finish
#print axioms text
#print axioms program
#print axioms image
#print axioms deterministic
#print axioms length

end CVPRelease.BatchSetup
