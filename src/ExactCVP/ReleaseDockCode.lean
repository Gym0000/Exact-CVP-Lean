import ExactCVP.ReleaseDockAddress

/-!
# A fixed straight-line suffix for ShiftBlock

Only registers 210, 211, 212 and 249 supply values to this suffix. Its
three temporaries 20–22 are already scratch for the preceding shift.
-/

namespace CVPRelease.Dock

open CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

/-- Register 213 receives the end of the encoded tables. Keep the factor three. -/
def tableOps : Ops :=
  [.const r[20] 3, .mul r[213] r[210] r[210], .mul r[213] r[20] r[213],
   .add r[213] r[212] r[213]]

/-- Form the field count in 21, then set both pointers to the field end. -/
def fieldOps : Ops :=
  [.mul r[21] r[211] r[211], .mul r[21] r[20] r[21], .const r[20] 1,
   .add r[21] r[20] r[21], .add r[204] r[213] r[21], .add r[200] r[213] r[21]]

/-- Multiply the field count by the per-field allowance computed from 249. -/
def payloadOps : Ops :=
  [.const r[220] 22, .mul r[220] r[220] r[249], .const r[22] 2,
   .add r[220] r[220] r[22], .mul r[21] r[220] r[21]]

/-- Advance past the header, the reserved payload and the multiplier allowance. -/
def bankOps : Ops :=
  [.add r[220] r[204] r[20], .add r[220] r[220] r[21], .add r[220] r[220] r[249]]

def ops : Ops := tableOps ++ (fieldOps ++ (payloadOps ++ bankOps))
def setup : Text := block ops
def text : Text := .seq ShiftBlock.text setup

def setupCode (pc : ℕ) : Program := fragment ctl (lowered setup) pc

/-- The entire deterministic prefix, relocated at the absolute entry PC. -/
def code (pc : ℕ) : Program := ShiftBlock.program pc ++ setupCode (pc+244)

theorem ops_length : ops.length = 18 := rfl
theorem setup_size : (lowered setup).size = 18 := rfl
theorem text_size : (lowered text).size = 262 := rfl
theorem deterministic : coinFree (lowered text) = true := rfl

/-- The lowered suffix is independent of placement. In particular it
contains neither indirect memory transfers nor any control transfer. -/
theorem setupCode_eq (pc : ℕ) : setupCode pc =
    [.const 20 3, .mul 213 210 210, .mul 213 20 213, .add 213 212 213,
     .mul 21 211 211, .mul 21 20 21, .const 20 1, .add 21 20 21,
     .add 204 213 21, .add 200 213 21, .const 220 22, .mul 220 220 249,
     .const 22 2, .add 220 220 22, .mul 21 220 21, .add 220 204 20,
     .add 220 220 21, .add 220 220 249] := rfl

theorem code_eq (pc : ℕ) : code pc = fragment ctl (lowered text) pc := by
  change _ = fragment ctl (.seq (lowered ShiftBlock.text) (lowered setup)) pc
  rw [fragment_seq, ShiftBlock.text_size]
  rfl

theorem code_length (pc : ℕ) : (code pc).length = 262 := by
  rw [code_eq, fragment_length, text_size]

def setupWrites : Finset ℕ := {20, 21, 22, 200, 204, 213, 220}
def writes (base N : ℕ) := ShiftBlock.writes base N ∪ setupWrites

theorem mem_setupWrites {i : ℕ} :
    i ∈ setupWrites ↔ 20 ≤ i ∧ i ≤ 22 ∨ i = 200 ∨ i = 204 ∨ i = 213 ∨ i = 220 := by
  simp only [setupWrites, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem mem_writes {i base N : ℕ} :
    i ∈ writes base N ↔ (20 ≤ i ∧ i < 36) ∨ i = 200 ∨ i = 204 ∨ i = 211 ∨ i = 213 ∨
      i = 214 ∨ i = 218 ∨ i = 220 ∨ i = 240 ∨ i = 249 ∨ i = 256 ∨
      (base ≤ i ∧ i < dst base N) := by
  rw [writes, Finset.mem_union, ShiftBlock.mem_writes, mem_setupWrites, dst]
  omega

theorem writes_card {base : ℕ} (low : 258 ≤ base) (N : ℕ) :
    (writes base N).card = 3*(N*N) + 26 := by
  let extra : Finset ℕ := {200, 204, 213, 220}
  have same : writes base N = ShiftBlock.writes base N ∪ extra := by
    ext i
    simp only [mem_writes, dst, Finset.mem_union, ShiftBlock.mem_writes, extra,
      Finset.mem_insert, Finset.mem_singleton]
    omega
  have sep : Disjoint (ShiftBlock.writes base N) extra := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hx
    simp only [ShiftBlock.mem_writes, extra, Finset.mem_insert, Finset.mem_singleton] at hi hx
    omega
  rw [same, Finset.card_union_of_disjoint sep, ShiftBlock.writes_card (by omega),
    show extra.card = 4 by unfold extra; decide]

/-- The only external reads of the straight-line part. -/
structure Scalars (base N h : ℕ) (u : Memory) : Prop where
  dim : u 210 = (N : ℤ)
  side : u 211 = (padSize N h : ℤ)
  dest : u 212 = (base : ℤ)
  length : u 249 = (Walk.multiplierBits N h : ℤ)

/-- The four new physical descriptors. The tape is dead before serialization. -/
structure Pointers (base N h : ℕ) (u : Memory) : Prop where
  fields : u 213 = (dst base N : ℤ)
  header : u 204 = (p base N h : ℤ)
  tape : u 200 = (p base N h : ℤ)
  guest : u 220 = (bank base N h : ℤ)

/-- Sufficient even if the address of the bank is outside the access window. -/
structure Room (W : Window) (base N h : ℕ) : Prop where
  high : 256 < W.hi
  wide : (bank base N h).size ≤ (W.env 0).width

variable {W : Window} {base N h w : ℕ}

theorem room (low : 258 ≤ base) (small : h ≤ ShiftBlock.edgeWidth w N) :
    Room (window base N w) base N h :=
  ⟨lt_of_lt_of_le (by omega : 256 < base) (base_le_dst base N), bank_width small base⟩

theorem Room.word (b : Room W base N h) {x : ℕ} (le : x ≤ bank base N h) :
    bits (x : ℤ) ≤ (W.env 0).width :=
  (Nat.size_le_size le).trans b.wide

theorem p_le_bank (base N h : ℕ) : p base N h ≤ bank base N h :=
  (Nat.le_add_right ..).trans (tape_fits base N h)

theorem dst_le_bank (base N h : ℕ) : dst base N ≤ bank base N h :=
  (dst_lt_p base N h).le.trans (p_le_bank base N h)

#print axioms tableOps
#print axioms fieldOps
#print axioms payloadOps
#print axioms bankOps
#print axioms ops
#print axioms setup
#print axioms text
#print axioms setupCode
#print axioms setupCode_eq
#print axioms code
#print axioms code_eq
#print axioms code_length
#print axioms deterministic
#print axioms writes_card

end CVPRelease.Dock
