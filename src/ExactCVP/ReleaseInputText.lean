import ExactCVP.ReleaseInputLayout

/-!
# A structured continuation for the resident CVP array

The two jumps at the start of the raw program are already resolved machine
instructions. We keep that image intact. A separate fixed seven-instruction
Text, usable starting at PC 88, computes the two array pointers, the lengths
in words, and the difference between the observed and expected end cursors.
The block overwrites only cells 12 through 18 and accepts arbitrary old words
there. It makes no decision about the validity of untrusted dimensions.
-/

namespace CVPRelease.Input

open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.Structured (SameOutside)
open RSA.RAM.Lib.Compose
open CVPBase.Encoding CVPBase.RAM
open Spec (Basis cvpBits)

variable {m n : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {u v : LinftySVP.Algorithm.Memory}

/-- All seven operations have fixed direct register operands. -/
def layoutOps : Ops :=
  [.const ⟨12, by decide⟩ 32,
   .mul ⟨13, by decide⟩ ⟨30, by decide⟩ ⟨31, by decide⟩,
   .add ⟨14, by decide⟩ ⟨13, by decide⟩ ⟨13, by decide⟩,
   .add ⟨15, by decide⟩ ⟨12, by decide⟩ ⟨14, by decide⟩,
   .add ⟨16, by decide⟩ ⟨30, by decide⟩ ⟨30, by decide⟩,
   .add ⟨17, by decide⟩ ⟨15, by decide⟩ ⟨16, by decide⟩,
   .sub ⟨18, by decide⟩ ⟨7, by decide⟩ ⟨17, by decide⟩]

def layoutText : Text := block layoutOps

def layoutWrites : Finset ℕ := Finset.Ico 12 19

theorem layout_clean : RSA.Machine.Primitives.coinFree (lowered layoutText) = true := rfl

@[simp] theorem layout_size : (lowered layoutText).size = 7 := rfl

/-- This window is used only to price the actual source operations. There is
no allocation instruction and no precondition on the unused memory. -/
def window (L : ℕ) : Window := ⟨258, 258 + 33 * L, L, by decide⟩

/-- The registers set by the structured caller alongside the untouched result. -/
structure Ready (B : Basis m n) (t : Fin m → ℚ) (u : LinftySVP.Algorithm.Memory)
    : Prop extends Resident B t u where
  matrixStart : u 12 = 32
  entries : u 13 = ↑(m * n)
  matrixWords : u 14 = ↑(2 * (m * n))
  targetStart : u 15 = ↑(targetBase m n)
  targetWords : u 16 = ↑(2 * m)
  expected : u 17 = ↑(targetBase m n + 2 * m)
  difference : u 18 = 0

theorem Resident.keep_layout (r : Resident B t u) (fr : SameOutside layoutWrites u v) :
    Resident B t v := by
  have high (a : ℕ) (ha : 30 ≤ a) : v a = u a := fr a (by simp [layoutWrites]; omega)
  have low (a : ℕ) (ha : a < 12) : v a = u a := fr a (by simp [layoutWrites]; omega)
  have sep := (Relocate.separation (cvpBits B t).length).1
  refine ⟨(low 9 (by decide)).trans r.status, (low 11 (by decide)).trans r.count,
    (low 7 (by decide)).trans r.next, (high 30 le_rfl).trans r.height,
    (high 31 (by decide)).trans r.rank, fun i => (high _ (by omega)).trans (r.matrix i),
    fun i => (high _ (by unfold targetBase; omega)).trans (r.vector i),
    (high _ sep).trans r.saved.header, fun i => (high _ (by omega)).trans (r.saved.tag i)⟩

/-- Even for zero rows the column count is charged at its full bit width. -/
theorem field_width {zs : List ℤ} {x : ℤ} (hx : x ∈ zs) :
    LinftySVP.Algorithm.bits x ≤ (encode zs).length := by
  have h := digits_le_pack (zs.map Signed.ofInt) (Signed.ofInt x)
    (List.mem_map.mpr ⟨x, hx, rfl⟩)
  rw [Signed.digits_length] at h
  exact h

private theorem layout_safe (r : Resident B t u) :
    safeBlock (window (cvpBits B t).length) layoutOps u := by
  let w := window (cvpBits B t).length
  have high : 32 ≤ w.hi := by unfold w window; simp; omega
  have small : targetBase m n + 2 * m ≤ w.hi := by
    have h := fields_count_le B t
    unfold fieldCount at h
    change 32 + 2 * (m * n) + 2 * m ≤ 258 + 33 * (cvpBits B t).length
    omega
  have dim : LinftySVP.Algorithm.bits (n : ℤ) ≤ (w.env 0).width :=
    data_word (field_width (zs := fields B t) (by simp [fields, Spec.basisFields]))
  have row := address_word (w := w) (i := m) (by omega)
  have prod := address_word (w := w) (i := m * n) (by unfold targetBase at small; omega)
  have base := address_word (w := w) (i := 32) high
  have mat := address_word (w := w) (i := 2 * (m * n)) (by unfold targetBase at small; omega)
  have vec := address_word (w := w) (i := 2 * m) (by omega)
  have start := address_word (w := w) (i := targetBase m n) (by omega)
  have stop := address_word (w := w) small
  change safeBlock w layoutOps u
  simp [layoutOps, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower,
    LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval,
    memoryAddresses, operands, Finsupp.update_apply, r.height, r.rank, r.next]
  simp only [targetBase, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, two_mul] at *
  (repeat' apply And.intro) <;> first | assumption | omega

/-- A genuine Runs certificate, hence Steps and PrefixIn for every placement.
The m and n here describe the resident data. No dimension occurs in the text. -/
theorem layout_runs (r : Resident B t u) :
    Runs (window (cvpBits B t).length) layoutText u 7 layoutWrites (Ready B t) := by
  have writes : writesIn layoutWrites layoutOps u := by
    simp [layoutOps, writesIn, layoutWrites, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.writeAddress]
  have fr := evalBlock_frame writes
  refine Runs.block layoutOps (layout_safe r) writes ?_
  refine ⟨r.keep_layout fr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [layoutOps, evalBlock, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply, r.height, r.rank, r.next,
      targetBase, two_mul]

end CVPRelease.Input

#print axioms CVPRelease.Input.layoutOps
#print axioms CVPRelease.Input.layoutText
#print axioms CVPRelease.Input.layout_runs
