import ExactCVP.ReleaseScheduleRAMOrder

/-! # Three fixed, straight-line fragments

The prologue saves the immutable arguments and forms the three rounded
lengths, the inner product, and the total. The header and epilogue each
initialize their own temporaries. Only the epilogue reads register 220.
Registers 157 through 159 are left available to the caller.
-/
namespace CVPRelease.ScheduleRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

def saveOps : Ops :=
  [.const ⟨20, by decide⟩ 0,
   .add ⟨130, by decide⟩ ⟨100, by decide⟩ ⟨20, by decide⟩,
   .add ⟨131, by decide⟩ ⟨101, by decide⟩ ⟨20, by decide⟩,
   .add ⟨132, by decide⟩ ⟨102, by decide⟩ ⟨20, by decide⟩,
   .add ⟨133, by decide⟩ ⟨103, by decide⟩ ⟨20, by decide⟩,
   .add ⟨134, by decide⟩ ⟨104, by decide⟩ ⟨20, by decide⟩,
   .add ⟨135, by decide⟩ ⟨108, by decide⟩ ⟨20, by decide⟩,
   .add ⟨136, by decide⟩ ⟨109, by decide⟩ ⟨20, by decide⟩,
   .add ⟨137, by decide⟩ ⟨110, by decide⟩ ⟨20, by decide⟩]

/-- Compute each ceiling as one plus the quotient of the predecessor. -/
def ceilingOps : Ops :=
  [.const ⟨21, by decide⟩ 1,
   .sub ⟨152, by decide⟩ ⟨100, by decide⟩ ⟨21, by decide⟩,
   .ediv ⟨152, by decide⟩ ⟨152, by decide⟩ ⟨104, by decide⟩,
   .add ⟨152, by decide⟩ ⟨152, by decide⟩ ⟨21, by decide⟩,
   .sub ⟨153, by decide⟩ ⟨101, by decide⟩ ⟨21, by decide⟩,
   .ediv ⟨153, by decide⟩ ⟨153, by decide⟩ ⟨104, by decide⟩,
   .add ⟨153, by decide⟩ ⟨153, by decide⟩ ⟨21, by decide⟩,
   .sub ⟨154, by decide⟩ ⟨102, by decide⟩ ⟨21, by decide⟩,
   .ediv ⟨154, by decide⟩ ⟨154, by decide⟩ ⟨104, by decide⟩,
   .add ⟨154, by decide⟩ ⟨154, by decide⟩ ⟨21, by decide⟩]

def totalOps : Ops :=
  [.mul ⟨155, by decide⟩ ⟨153, by decide⟩ ⟨154, by decide⟩,
   .mul ⟨156, by decide⟩ ⟨152, by decide⟩ ⟨155, by decide⟩,
   .add ⟨150, by decide⟩ ⟨156, by decide⟩ ⟨20, by decide⟩,
   .const ⟨151, by decide⟩ 0,
   .const ⟨141, by decide⟩ 0]

def prologueOps : Ops := saveOps ++ (ceilingOps ++ totalOps)
def prologue : Text := block prologueOps

/-- Split 151 into a slab number and an offset, then split the offset. -/
def headerOps : Ops :=
  [.const ⟨20, by decide⟩ 0,
   .ediv ⟨105, by decide⟩ ⟨151, by decide⟩ ⟨155, by decide⟩,
   .emod ⟨21, by decide⟩ ⟨151, by decide⟩ ⟨155, by decide⟩,
   .ediv ⟨106, by decide⟩ ⟨21, by decide⟩ ⟨154, by decide⟩,
   .emod ⟨107, by decide⟩ ⟨21, by decide⟩ ⟨154, by decide⟩,
   .add ⟨138, by decide⟩ ⟨105, by decide⟩ ⟨20, by decide⟩,
   .add ⟨139, by decide⟩ ⟨106, by decide⟩ ⟨20, by decide⟩,
   .add ⟨140, by decide⟩ ⟨107, by decide⟩ ⟨20, by decide⟩]

def header : Text := block headerOps

/-- The frontier is supplied by the physical return, even on the last visit. -/
def epilogueOps : Ops :=
  [.const ⟨20, by decide⟩ 0,
   .add ⟨111, by decide⟩ ⟨220, by decide⟩ ⟨20, by decide⟩,
   .const ⟨20, by decide⟩ 1,
   .add ⟨151, by decide⟩ ⟨151, by decide⟩ ⟨20, by decide⟩,
   .sub ⟨150, by decide⟩ ⟨150, by decide⟩ ⟨20, by decide⟩]

def epilogue : Text := block epilogueOps

def prologueWrites : Finset ℕ :=
  ⟨[20,21,130,131,132,133,134,135,136,137,141,150,151,152,153,154,155,156], by decide⟩
def headerWrites : Finset ℕ := ⟨[20,21,105,106,107,138,139,140], by decide⟩
def epilogueWrites : Finset ℕ := ⟨[20,111,150,151], by decide⟩

theorem mem_prologueWrites {j : ℕ} : j ∈ prologueWrites ↔
    ((20 ≤ j ∧ j < 22 ∨ 130 ≤ j ∧ j < 138) ∨ j = 141) ∨ 150 ≤ j ∧ j < 157 := by
  simp [prologueWrites]
  omega

theorem mem_headerWrites {j : ℕ} : j ∈ headerWrites ↔
    (20 ≤ j ∧ j < 22 ∨ 105 ≤ j ∧ j < 108) ∨ 138 ≤ j ∧ j < 141 := by
  simp [headerWrites]
  omega

theorem mem_epilogueWrites {j : ℕ} : j ∈ epilogueWrites ↔
    j = 20 ∨ j = 111 ∨ j = 150 ∨ j = 151 := by
  simp [epilogueWrites]

def code (body : Text) (pc : ℕ) : Program := fragment ctl (lowered body) pc

theorem code_length (body : Text) (pc : ℕ) : (code body pc).length = (lowered body).size :=
  fragment_length ..

theorem prologue_size : (lowered prologue).size = 24 := rfl
theorem header_size : (lowered header).size = 8 := rfl
theorem epilogue_size : (lowered epilogue).size = 5 := rfl

theorem deterministic :
    coinFree (lowered prologue) = true ∧ coinFree (lowered header) = true ∧
    coinFree (lowered epilogue) = true := ⟨rfl,rfl,rfl⟩

theorem lengths (p q r : ℕ) :
    (code prologue p).length = 24 ∧ (code header q).length = 8 ∧
    (code epilogue r).length = 5 := by
  simp only [code_length, prologue_size, header_size, epilogue_size, and_self]

#print axioms prologue
#print axioms header
#print axioms epilogue
#print axioms code
#print axioms prologueWrites
#print axioms headerWrites
#print axioms epilogueWrites

end CVPRelease.ScheduleRAM
