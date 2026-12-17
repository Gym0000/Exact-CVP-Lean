import ExactCVP.ReleaseBlockABI

/-!
# Returning a checked block coordinate

The entry jump precedes every use of the candidate, the dimension and the
block pointer. On the positive arm, two quotients and three remainders
extract the low digits directly. All three loads precede the equality test.
-/

namespace CVPRelease.VerifyBlock

open CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

/-- A reader on ordinary functions. The output tag gates all three projections. -/
def observe (N : ℕ) (m : ℕ → ℤ) : Option (Coord N) :=
  if m 250 = 1 then
    if h : (m 251).toNat < N ∧ (m 252).toNat < N ∧ (m 253).toNat < N then
      some (⟨_, h.1⟩, ⟨_, h.2.1⟩, ⟨_, h.2.2⟩)
    else none
  else none

theorem observe_eq (N : ℕ) :
    (fun m : Memory => observe N m) = BlockABI.observe N := rfl

theorem observe_result {N : ℕ} {m : Memory} {p : Option (Coord N)}
    (h : BlockABI.Result m p) : observe N m = p :=
  BlockABI.observe_result m h

/-- Register 20 holds the successively shortened quotient. -/
def digitOps : Ops :=
  [.emod r[253] r[245] r[210], .ediv r[20] r[245] r[210],
   .emod r[252] r[20] r[210], .ediv r[20] r[20] r[210],
   .emod r[251] r[20] r[210]]

/-- The AB, BC and CA bases are now in 212, 21 and 22 respectively. -/
def baseOps : Ops :=
  [.mul r[20] r[210] r[210], .add r[21] r[212] r[20], .add r[22] r[21] r[20]]

/-- Row-major addressing with cyclic pairs (i,j), (j,k), (k,i). -/
def addressOps : Ops :=
  [.mul r[23] r[251] r[210], .add r[23] r[212] r[23], .add r[23] r[23] r[252],
   .mul r[24] r[252] r[210], .add r[24] r[21] r[24], .add r[24] r[24] r[253],
   .mul r[25] r[253] r[210], .add r[25] r[22] r[25], .add r[25] r[25] r[251]]

def loadOps : Ops :=
  [.load r[23] r[23], .load r[24] r[24], .load r[25] r[25]]

def sumOps : Ops :=
  [.add r[23] r[23] r[24], .add r[23] r[23] r[25]]

/-- For positive A and B, (A / B) * (B / A) is the equality bit.
Increment both operands first so both divisions are always defined. -/
def compareOps : Ops :=
  [.const r[20] 1, .add r[21] r[23] r[20], .add r[22] r[245] r[20],
   .ediv r[23] r[21] r[22], .ediv r[24] r[22] r[21], .mul r[250] r[23] r[24]]

def abortOps : Ops := [.const r[250] 0]

def prepare : Text := .seq (block digitOps) (.seq (block baseOps) (block addressOps))
def finish : Text := .seq (block sumOps) (block compareOps)
def candidate : Text := .seq prepare (.seq (block loadOps) finish)

/-- Closed hardware shared by all input sizes, flag values and placements. -/
def text : Text := .ifPos r[246] candidate (block abortOps)

/-- Place the returning text without appending a halt instruction. -/
def code (pc : ℕ) : Program := fragment ctl (lowered text) pc

theorem clean : coinFree (lowered text) = true := rfl
theorem size : (lowered text).size = 32 := rfl
theorem code_length (pc : ℕ) : (code pc).length = 32 := by
  rw [code, fragment_length, size]

/-- Exactly four ticks on abort, including the transfer past the candidate arm. -/
def ticks : Option ℕ → ℕ
  | none => 4
  | some _ => 29

theorem ticks_le (r : Option ℕ) : ticks r ≤ 29 := by cases r <;> simp [ticks]

def writes : Finset ℕ := rg 20 6 ∪ rg 250 4 ∪ {256}

theorem mem_writes {a : ℕ} :
    a ∈ writes ↔ (20 ≤ a ∧ a < 26) ∨ (250 ≤ a ∧ a < 254) ∨ a = 256 := by
  simp only [writes, Finset.mem_union, mem_rg, Finset.mem_singleton, or_assoc]

theorem preserved {m u : Memory} (frame : SameOutside writes m u) :
    (∀ a, 200 ≤ a → a < 250 → u a = m a) ∧ u 254 = m 254 ∧ u 255 = m 255 ∧
    ∀ a, 256 < a → u a = m a := by
  refine ⟨fun a _ _ => frame a ?_, frame 254 ?_, frame 255 ?_, fun a _ => frame a ?_⟩ <;>
    rw [mem_writes] <;> omega

#print axioms observe
#print axioms observe_eq
#print axioms text
#print axioms code
#print axioms clean
#print axioms ticks
#print axioms preserved

end CVPRelease.VerifyBlock
