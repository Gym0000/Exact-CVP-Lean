import ExactCVP.ReleaseScheduleRAMTraversal

/-! # Placement-independent images and direct register accesses -/
namespace CVPRelease.ScheduleRAM

open LinftySVP.Algorithm LinftySVP.Layered

def prologueCode : Program := code prologue 0
def headerCode : Program := code header 0
def epilogueCode : Program := code epilogue 0

theorem prologue_image (pc : ℕ) : code prologue pc = prologueCode := (fixed pc 0).1
theorem header_image (pc : ℕ) : code header pc = headerCode := (fixed pc 0).2.1
theorem epilogue_image (pc : ℕ) : code epilogue pc = epilogueCode := (fixed pc 0).2.2

/-- Only two temporaries, the ABI words, and seven persistent registers
are named. The last three persistent registers and 256 remain untouched. -/
def permitted (j : ℕ) : Bool :=
  decide (20 ≤ j ∧ j ≤ 21 ∨ 100 ≤ j ∧ j ≤ 111 ∨ 130 ≤ j ∧ j ≤ 141 ∨
    150 ≤ j ∧ j ≤ 156 ∨ j = 220)

/-- A syntactic classification of already compiled instructions. -/
def direct : Instr → Bool
  | .const d _ => permitted d
  | .add d x y | .sub d x y | .mul d x y | .ediv d x y | .emod d x y =>
    permitted d && permitted x && permitted y
  | _ => false

def divisions : Instr → Bool
  | .ediv .. => true
  | _ => false

def remainders : Instr → Bool
  | .emod .. => true
  | _ => false

theorem all_direct (p q r : ℕ) :
    (code prologue p).all direct = true ∧ (code header q).all direct = true ∧
      (code epilogue r).all direct = true := by
  rw [prologue_image,header_image,epilogue_image]
  decide

theorem split_counts (p q r : ℕ) :
    (code prologue p).countP divisions = 3 ∧ (code prologue p).countP remainders = 0 ∧
    (code header q).countP divisions = 2 ∧ (code header q).countP remainders = 2 ∧
    (code epilogue r).countP divisions = 0 ∧ (code epilogue r).countP remainders = 0 := by
  rw [prologue_image,header_image,epilogue_image]
  decide

theorem direct_addresses {op : Instr} (h : direct op = true) (m : Memory) :
    ∀ j ∈ memoryAddresses m op, permitted j = true := by
  cases op <;> simp [direct,memoryAddresses,and_assoc] at h ⊢ <;> exact h

/-- Includes the read addresses of the real instruction at any absolute
offset of any of the three fragments, for every memory at that PC. -/
theorem placed_addresses {H image : Program} {pc j : ℕ} {op : Instr}
    (pl : Guest.Placed H pc image)
    (which : image = prologueCode ∨ image = headerCode ∨ image = epilogueCode)
    (offset : j < image.length) (fetch : H[pc+j]? = some op) (m : Memory) :
    ∀ k ∈ memoryAddresses m op, permitted k = true := by
  have ok : image.all direct = true := by
    obtain ⟨p,q,r⟩ := all_direct 0 0 0
    rcases which with rfl | rfl | rfl
    · exact p
    · exact q
    · exact r
  rw [pl j offset] at fetch
  exact direct_addresses (List.all_eq_true.mp ok op (List.mem_of_getElem? fetch)) m

theorem footprint_sizes :
    prologueWrites.card = 18 ∧ headerWrites.card = 8 ∧ epilogueWrites.card = 4 := by decide

#print axioms prologueCode
#print axioms headerCode
#print axioms epilogueCode
#print axioms all_direct
#print axioms split_counts
#print axioms placed_addresses

end CVPRelease.ScheduleRAM
