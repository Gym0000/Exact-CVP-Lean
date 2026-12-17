import ExactCVP.ReleaseDenomRAMPlaced

/-!
# The public order and its denominator

The loader writes two dimension fields, then the complete rectangle by
rows, then the complete target. The reference product groups a target
factor with each matrix row. The list identity below distinguishes these
orders before commutativity is used.
-/

namespace CVPRelease.DenomRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis fractions rows cvpBits)
open CVPBase.Distance (denominator clear)
open Edge (ExactRun)

variable {r n s dst p : ℕ} {B : Basis r n} {t : Fin r → ℚ}
  {m u : Memory} {W : Window} {P : Program} {x z : State}

/-- Index of a matrix entry in the first part of the flat array. -/
def offset (i : Fin r) (j : Fin n) : Fin (r*n) :=
  ⟨i.val*n+j.val, Edge.flat_bound i j⟩

theorem offset_pair (i : Fin r) (j : Fin n) :
    ((offset i j).divNat, (offset i j).modNat) = (i,j) := by
  have h : offset i j = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val*n+j.val = j.val+n*i.val
    rw [Nat.mul_comm, Nat.add_comm]
  rw [h]
  exact finProdFinEquiv.symm_apply_apply (i,j)

def flatRats (B : Basis r n) (t : Fin r → ℚ) : Fin (r*n+r) → ℚ :=
  Fin.append (fun k : Fin (r*n) => B k.divNat k.modNat) t

def pairs (B : Basis r n) (t : Fin r → ℚ) : Fin (r*n+r) → Pair :=
  fun k => ofRat (flatRats B t k)

theorem matrix_index (B : Basis r n) (t : Fin r → ℚ) (i : Fin r) (j : Fin n) :
    flatRats B t (Fin.castAdd r (offset i j)) = B i j := by
  rw [flatRats, Fin.append_left]
  exact congrArg₂ B (congrArg Prod.fst (offset_pair i j)) (congrArg Prod.snd (offset_pair i j))

theorem target_index (B : Basis r n) (t : Fin r → ℚ) (i : Fin r) :
    flatRats B t (Fin.natAdd (r*n) i) = t i :=
  Fin.append_right _ _ _

theorem flat_order (B : Basis r n) (t : Fin r → ℚ) :
    List.ofFn (flatRats B t) = rows B ++ List.ofFn t := by
  rw [flatRats, List.ofFn_fin_append, List.ofFn_mul]
  apply congrArg (· ++ List.ofFn t)
  unfold rows
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  exact congrArg₂ B (congrArg Prod.fst (offset_pair i j)) (congrArg Prod.snd (offset_pair i j))

theorem field_order (B : Basis r n) (t : Fin r → ℚ) :
    Input.fields B t = (r : ℤ) :: (n : ℤ) :: fractions (List.ofFn (flatRats B t)) := by
  rw [flat_order, fractions, List.flatMap_append]
  rfl

theorem after_header (B : Basis r n) (t : Fin r → ℚ) :
    (Input.fields B t).drop 2 = fractions (List.ofFn (flatRats B t)) := by
  rw [field_order]
  rfl

theorem after_length (B : Basis r n) (t : Fin r → ℚ) :
    ((Input.fields B t).drop 2).length = 2*(r*n+r) := by
  rw [after_header, Input.fractions_length, List.length_ofFn]

theorem matrix_map (B : Basis r n) (f : ℚ → ℕ) :
    (rows B).map f = (List.ofFn fun i => List.ofFn fun j => f (B i j)).flatten := by
  simp only [rows, List.map_flatten, List.map_ofFn, Function.comp_def]

theorem public_product (B : Basis r n) (t : Fin r → ℚ) :
    product (pairs B t) = denominator B t := by
  change (List.ofFn fun i => (flatRats B t i).den).foldr (· * ·) 1 = _
  rw [← List.prod_eq_foldr, List.ofFn_comp' (flatRats B t) Rat.den, flat_order,
    List.map_append, matrix_map, List.prod_append, List.prod_flatten, List.map_ofFn,
    List.map_ofFn, List.prod_ofFn, List.prod_ofFn, denominator, Finset.prod_mul_distrib]
  simp only [Function.comp_def, List.prod_ofFn, mul_comm]

theorem public_inputDen (B : Basis r n) (t : Fin r → ℚ) :
    product (pairs B t) = Twice.inputDen B t :=
  (public_product B t).trans (Twice.inputDen_eq B t).symm

theorem public_scaled (B : Basis r n) (t : Fin r → ℚ) (k : Fin (r*n+r)) :
    scaled (pairs B t) k = clear (Twice.inputDen B t) (flatRats B t k) := by
  rw [scaled, public_inputDen]
  rfl

/-- One copy of the actual input bit length pays for all arithmetic words
at once, without an extra factor equal to the number of entries. -/
theorem public_payload (B : Basis r n) (t : Fin r → ℚ) :
    payload (pairs B t) ≤ (cvpBits B t).length := by
  have bound (x : ℚ) : weight (ofRat x) ≤ Wire.fractionLength x := by
    change max x.num.natAbs.size x.den.size ≤ _
    rw [Wire.fractionLength_eq]
    omega
  have lengths : (∑ i, Wire.fractionLength (flatRats B t i)) =
      (∑ i, ∑ j, Wire.fractionLength (B i j)) + ∑ i, Wire.fractionLength (t i) := by
    rw [← List.sum_ofFn, List.ofFn_comp' (flatRats B t) Wire.fractionLength,
      flat_order, List.map_append, matrix_map, List.sum_append, List.sum_flatten,
      List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn]
    simp only [Function.comp_def, List.sum_ofFn]
  rw [payload, Wire.cvpBits_length]
  have h : (∑ i, weight (pairs B t i)) ≤ ∑ i, Wire.fractionLength (flatRats B t i) :=
    Finset.sum_le_sum fun i _ => bound _
  omega

theorem parsed_ready (args : Args s dst (r*n+r) m)
    (data : WordsAt m s ((Input.fields B t).drop 2)) : Ready s dst (pairs B t) m := by
  rw [after_header] at data
  exact ⟨args, fun i => (Input.vector_pair _ data i).1, fun i => (Input.vector_pair _ data i).2⟩

theorem parsed_tail (data : WordsAt m p (Input.fields B t)) :
    WordsAt m (p+2) ((Input.fields B t).drop 2) := by
  rw [field_order] at data ⊢
  exact (wordsAt_cons.mp (wordsAt_cons.mp data).2).2

/-- The true parser returns its first numerator at 32. -/
theorem resident_tail (h : Input.Resident B t m) :
    WordsAt m 32 ((Input.fields B t).drop 2) := by
  rw [after_header, flat_order, fractions, List.flatMap_append]
  change WordsAt m 32 (fractions (rows B) ++ fractions (List.ofFn t))
  have matrix : WordsAt m 32 (fractions (rows B)) := by rw [Input.matrix_words]; exact h.matrix
  have vector : WordsAt m (32 + (fractions (rows B)).length) (fractions (List.ofFn t)) := by
    rw [Input.fractions_length, Input.basis_rows_length]
    exact h.vector
  intro i
  rw [List.get_eq_getElem]
  by_cases lt : i.val < (fractions (rows B)).length
  · rw [List.getElem_append_left lt]
    exact wordsAt_get matrix _ lt
  · have ge := Nat.le_of_not_lt lt
    rw [List.getElem_append_right ge]
    have len := i.isLt.trans_eq (List.length_append (as := fractions (rows B)) (bs := fractions (List.ofFn t)))
    have hv := wordsAt_get vector (i.val - (fractions (rows B)).length) (by omega)
    rw [Nat.add_assoc, Nat.add_sub_of_le ge] at hv
    exact hv

#print axioms public_product
#print axioms public_payload
#print axioms parsed_ready
#print axioms resident_tail

end CVPRelease.DenomRAM
