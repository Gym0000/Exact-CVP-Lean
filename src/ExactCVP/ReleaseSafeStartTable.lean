import ExactCVP.ReleaseSafeStartMove

/-!
# The handoff to the two solver entries

All addresses here are absolute machine addresses. The fields include the
dimensions and both words of every rational, in public wire order.
-/

namespace CVPRelease.SafeStart

open LinftySVP.Algorithm (Program State Memory Instr bits addressBits run loadBits init execute
  WellFormed space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib (WordsAt PrefixIn rg)
open RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule)
open Spec (Basis cvpBits)

variable {m n L N : ℕ} {c : Schedule} {B : Basis m n} {t : Fin m → ℚ} {u v : Memory}

/-- The exclusive endpoint depends only on the encoded length and shape. -/
def free (L m n : ℕ) := F₀ L (Input.fieldCount m n)

theorem free_eq (B : Basis m n) (t : Fin m → ℚ) (L : ℕ) :
    F₀ L (Input.fields B t).length = free L m n := by rw [Input.fields_length]; rfl

theorem free_linear (B : Basis m n) (t : Fin m → ℚ) :
    free (cvpBits B t).length m n ≤ 258 + 34 * (cvpBits B t).length := by
  have := Input.fields_count_le B t
  unfold free F₀ a
  omega

theorem fits_input (c : Schedule) (B : Basis m n) (t : Fin m → ℚ) :
    Fits (window c (cvpBits B t).length (Input.fields B t).length)
      (cvpBits B t).length (Input.fields B t) := by
  refine ⟨?_, le_rfl, ?_⟩
  · rw [Input.fields_length]
    have := Input.fields_count_le B t
    omega
  · intro x hx
    have hw : bits x ≤ (cvpBits B t).length := Input.field_width hx
    simp only [window]
    omega

theorem nonempty (B : Basis m n) (t : Fin m → ℚ) : 0 < (Input.fields B t).length := by
  rw [Input.fields_length, Input.fieldCount]
  omega

/-- The exact values exported in the reserved input bank. -/
structure Registers (c : Schedule) (L m n : ℕ) (u : Memory) : Prop where
  rank : u 200 = ↑n
  divisor : u 201 = ↑c.q
  savings : u 202 = ↑c.h
  base : u 203 = ↑(a L)
  rows : u 204 = ↑m
  length : u 205 = ↑L
  firstFree : u 206 = ↑(free L m n)
  count : u 207 = ↑(Input.fieldCount m n)

theorem Registers.keep (h : Registers c L m n u) (fr : SameOutside Branch.writes u v) :
    Registers c L m n v :=
  ⟨(Branch.preserved fr le_rfl (by decide)).trans h.rank,
   (Branch.preserved fr (by decide) (by decide)).trans h.divisor,
   (Branch.preserved fr (by decide) (by decide)).trans h.savings,
   (Branch.preserved fr (by decide) (by decide)).trans h.base,
   (Branch.preserved fr (by decide) (by decide)).trans h.rows,
   (Branch.preserved fr (by decide) (by decide)).trans h.length,
   (Branch.preserved fr (by decide) (by decide)).trans h.firstFree,
   (Branch.preserved fr (by decide) (by decide)).trans h.count⟩

/-- Data available even if the rank test rejects. -/
structure Prepared (c : Schedule) (B : Basis m n) (t : Fin m → ℚ) (u : Memory) : Prop
    extends Registers c (cvpBits B t).length m n u where
  table : WordsAt u (a (cvpBits B t).length) (Input.fields B t)

theorem high_header (data : WordsAt u (a L) (Input.fields B t)) :
    u (a L) = ↑m ∧ u (a L + 1) = ↑n := by
  change WordsAt u (a L) ((m : ℤ) :: (n : ℤ) ::
    (Spec.fractions (Spec.rows B) ++ Spec.fractions (List.ofFn t))) at data
  exact ⟨(wordsAt_cons.mp data).1, (wordsAt_cons.mp (wordsAt_cons.mp data).2).1⟩

theorem Prepared.keep (h : Prepared c B t u) (fr : SameOutside Branch.writes u v) :
    Prepared c B t v := by
  refine ⟨h.toRegisters.keep fr, fun i => (fr _ ?_).trans (h.table i)⟩
  have := (beyond (cvpBits B t).length).1
  simp only [Branch.writes, Finset.mem_union, mem_rg, Finset.mem_singleton]
  omega

/-- The live dispatch postcondition, including the available zero bank. -/
structure Ready (c : Schedule) (B : Basis m n) (t : Fin m → ℚ) (u : Memory) : Prop
    extends Prepared c B t u where
  branch : Branch.Result c n u
  clean : Guest.Clean (free (cvpBits B t).length m n) u

/-- Both matrix and target are at locations read from the machine itself. -/
theorem Ready.arrays (h : Ready c B t u) :
    WordsAt u ((u 203).toNat + 2) (RSA.RAM.Lib.qm B) ∧
    WordsAt u ((u 203).toNat + 2 + 2*(m*n)) (Spec.fractions (List.ofFn t)) := by
  have data := h.table
  change WordsAt u _ ((m : ℤ) :: (n : ℤ) ::
    (Spec.fractions (Spec.rows B) ++ Spec.fractions (List.ofFn t))) at data
  have pairs := (wordsAt_cons.mp (wordsAt_cons.mp data).2).2
  rw [h.base, Int.toNat_natCast, ← Input.matrix_words]
  let xs := Spec.fractions (Spec.rows B)
  let ys := Spec.fractions (List.ofFn t)
  have len : xs.length = 2*(m*n) := by
    unfold xs
    rw [Input.fractions_length, Input.basis_rows_length]
  rw [← len]
  constructor
  · intro i
    have hi : i.val < (xs ++ ys).length := by
      rw [List.length_append]
      exact i.isLt.trans_le (Nat.le_add_right ..)
    exact (wordsAt_get pairs i.val hi).trans (List.getElem_append_left i.isLt)
  · intro i
    have hi : xs.length + i.val < (xs ++ ys).length := by
      rw [List.length_append]
      exact Nat.add_lt_add_left i.isLt _
    have eq := wordsAt_get pairs (xs.length + i.val) hi
    rw [List.getElem_append_right (Nat.le_add_right xs.length i.val), ← Nat.add_assoc] at eq
    simp only [Nat.add_sub_cancel_left] at eq
    exact eq

theorem Ready.basis_pair (h : Ready c B t u) (i : Fin m) (j : Fin n) :
    Input.PairAt u ((u 203).toNat + 2 + 2*(i.val*n+j.val)) (B i j) :=
  Input.matrix_pair B (by rw [Input.matrix_words]; exact h.arrays.1) i j

theorem Ready.target_pair (h : Ready c B t u) (i : Fin m) :
    Input.PairAt u ((u 203).toNat + 2 + 2*(m*n) + 2*i.val) (t i) :=
  Input.vector_pair t h.arrays.2 i

/-- Reading the actual length and base recovers every signed field. -/
theorem Ready.observe (h : Ready c B t u) :
    (List.ofFn fun i : Fin (u 207).toNat => u ((u 203).toNat + i.val)) = Input.fields B t := by
  apply List.ext_getElem
  · simp [h.count, Input.fields_length]
  · intro i _ hi
    simp only [List.getElem_ofFn, h.base, Int.toNat_natCast]
    exact wordsAt_get h.table _ hi

theorem Ready.zero_bank (h : Ready c B t u) :
    (u 206).toNat = (u 203).toNat + (u 207).toNat ∧ Guest.Clean (u 206).toNat u := by
  rw [h.firstFree, h.base, h.count, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast]
  exact ⟨rfl, h.clean⟩

theorem Ready.main_iff (h : Ready c B t u) : u 30 = 1 ↔ Regime.Valid c n :=
  h.branch.one_iff.trans Regime.runs_iff

end CVPRelease.SafeStart

#print axioms CVPRelease.SafeStart.free
#print axioms CVPRelease.SafeStart.fits_input
#print axioms CVPRelease.SafeStart.Ready.observe
#print axioms CVPRelease.SafeStart.Ready.basis_pair
#print axioms CVPRelease.SafeStart.Ready.target_pair
#print axioms CVPRelease.SafeStart.Ready.zero_bank
#print axioms CVPRelease.SafeStart.Ready.main_iff
