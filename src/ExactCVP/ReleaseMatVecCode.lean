import ExactCVP.ReleaseEdge

/-! # The rectangular product and its fixed RAM texts

At the inner test the accumulator contains the suffix starting at the
countdown value. A failed reply sets the effective dimension to zero.
No coordinate is fetched in that case, even if the output has positive length.
-/

namespace CVPRelease.MatVec

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge
open RSA.Machine.Primitives
open scoped Matrix


abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℤ
abbrev Vec (n : ℕ) := Fin n → ℤ

variable {m n w : ℕ} {D : Mat m n} {x y : Vec n} {a : ℤ}

/-- Arithmetic specifications use magnitude bits throughout. -/
def sumWidth (w n : ℕ) := 2*w + n.size
def outWidth (w n : ℕ) := 3*w + n.size

def product (a : ℤ) (D : Mat m n) (x : Vec n) : Vec m :=
  fun i => a * (D *ᵥ x) i

noncomputable def partialDot (x y : Vec n) (k : ℕ) : ℤ :=
  ∑ j : Fin n with k ≤ j.val, x j * y j

theorem partial_start (x y : Vec n) : partialDot x y n = 0 := by
  simp [partialDot, Nat.not_le_of_gt (Fin.isLt _)]

theorem partial_step (x y : Vec n) (i : Fin n) :
    partialDot x y i.val = x i * y i + partialDot x y (i.val+1) := by
  let s := Finset.univ.filter fun j : Fin n => i.val + 1 ≤ j.val
  have split : (Finset.univ.filter fun j : Fin n => i.val ≤ j.val) = insert i s := by
    ext j
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  unfold partialDot
  rw [split, Finset.sum_insert (by simp [s])]

theorem partial_end (x y : Vec n) : partialDot x y 0 = dotProduct x y := by
  simp [partialDot, dotProduct]

theorem mul_bits {u v : ℤ} (h : bits u ≤ w) (k : bits v ≤ w) :
    bits (u * v) ≤ 2*w := (bits_mul_bound ..).trans (by omega)

theorem partial_bits (hx : Fits w x) (hy : Fits w y) (k : ℕ) :
    bits (partialDot x y k) ≤ sumWidth w n := by
  let s := Finset.univ.filter fun j : Fin n => k ≤ j.val
  have card : s.card ≤ n := by simpa using Finset.card_le_univ s
  apply Nat.size_le.mpr
  rw [sumWidth, pow_add]
  calc
    _ ≤ ∑ j ∈ s, (x j * y j).natAbs := Int.natAbs_sum_le s _
    _ ≤ ∑ _j ∈ s, 2^(2*w) := Finset.sum_le_sum fun j _ =>
      (Nat.size_le.mp (mul_bits (hx j) (hy j))).le
    _ = 2^(2*w) * s.card := by simp [Nat.mul_comm]
    _ < _ := Nat.mul_lt_mul_of_pos_left (card.trans_lt (Nat.lt_size_self n)) (by positivity)

theorem image_bits (hD : FitsTable w D) (hx : Fits w x) :
    Fits (sumWidth w n) (D *ᵥ x) := by
  intro i
  change bits (dotProduct (D i) x) ≤ _
  rw [← partial_end]
  exact partial_bits (hD i) hx _

theorem product_bits (ha : bits a ≤ w) (hD : FitsTable w D) (hx : Fits w x) :
    Fits (outWidth w n) (product a D x) := by
  intro i
  have hi := image_bits hD hx i
  unfold product outWidth
  unfold sumWidth at hi
  exact (bits_mul_bound ..).trans (by omega)

/-- Entry descriptors 210 through 216 are m, n, D, x, y, a and the acceptance bit.
The unscaled entry installs one in place of the multiplier. -/
def startOps (scaled : Bool) : Ops :=
  [.const ⟨25, by decide⟩ 1, .mul ⟨26, by decide⟩ ⟨210, by decide⟩ ⟨25, by decide⟩,
   .mul ⟨202, by decide⟩ ⟨211, by decide⟩ ⟨216, by decide⟩,
   .mul ⟨28, by decide⟩ ⟨213, by decide⟩ ⟨25, by decide⟩,
   if scaled then .mul ⟨200, by decide⟩ ⟨215, by decide⟩ ⟨25, by decide⟩ else .const ⟨200, by decide⟩ 1]

def selectOps : Ops :=
  [.sub ⟨26, by decide⟩ ⟨26, by decide⟩ ⟨25, by decide⟩,
   .mul ⟨27, by decide⟩ ⟨26, by decide⟩ ⟨202, by decide⟩,
   .add ⟨27, by decide⟩ ⟨212, by decide⟩ ⟨27, by decide⟩]

def macOps : Ops := [.mul ⟨23, by decide⟩ ⟨23, by decide⟩ ⟨24, by decide⟩,
   .add ⟨22, by decide⟩ ⟨23, by decide⟩ ⟨22, by decide⟩]

def dotBody : Text := .seq (block loadOps) (block macOps)
def dotText : Text := .seq (block zeroOps) (.whilePos ⟨21, by decide⟩ dotBody)

def emitOps : Ops := [.mul ⟨22, by decide⟩ ⟨200, by decide⟩ ⟨22, by decide⟩,
   .add ⟨29, by decide⟩ ⟨214, by decide⟩ ⟨26, by decide⟩,
   .store ⟨29, by decide⟩ ⟨22, by decide⟩]
def rowBody : Text := .seq (block selectOps) (.seq dotText (block emitOps))
def kernel (scaled : Bool) : Text := .seq (block (startOps scaled)) (.whilePos ⟨26, by decide⟩ rowBody)

/-- Signed, untagged scaled matrix-vector product. -/
def rawText : Text := kernel true
/-- Apply an arbitrary integer change of basis without any scaling. -/
def imageText : Text := kernel false

def rawProgram (pc : ℕ) : Program := fragment ctl (lowered rawText) pc

theorem kernel_size (b : Bool) : (lowered (kernel b)).size = 31 := by cases b <;> rfl
theorem kernel_clean (b : Bool) : coinFree (lowered (kernel b)) = true := by cases b <;> rfl
theorem rawProgram_length (pc : ℕ) : (rawProgram pc).length = 31 := by
  rw [rawProgram, fragment_length, rawText, kernel_size]

def dotTicks (n : ℕ) := 3 + (n * (7 + 3) + 3)
def rowTicks (n : ℕ) := 3 + (dotTicks n + 3)
def ticks (m n : ℕ) := 5 + (m * (rowTicks n + 3) + 3)

theorem rate (m n : ℕ) : ticks m n = 8 + m * (10*n + 15) ∧
    ticks m n ≤ 15 * (1 + m * (n + 1)) := by
  unfold ticks rowTicks dotTicks
  constructor
  · ring
  · nlinarith [Nat.zero_le (m*n)]

theorem price_eq (W : Window) (L : ℕ) :
    W.unit L = 1 + 3 * addressBits (max W.hi L) +
      (W.width + addressBits (max W.hi L) + 2 + 1)^2 := rfl

#print axioms rawText
#print axioms imageText
#print axioms rawProgram
#print axioms product
#print axioms product_bits
#print axioms rate

end CVPRelease.MatVec
