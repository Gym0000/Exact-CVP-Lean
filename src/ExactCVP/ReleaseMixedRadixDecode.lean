import ExactCVP.ReleaseAdjacent
import ExactCVP.ReleaseLevelBits
import ExactCVP.ReleaseRegime

/-!
# Random access to the ordered leaves of the small-rank search

The remaining code is local to the current subtree. A step writes one
coordinate, using the actual suffix, and passes only the residue onwards.
The range factorization below preserves the order inside and between blocks.
-/

namespace CVPRelease.MixedRadix

open Spec
open Tiny (Table leafCount branches window center roundQ explore)

variable {m n k a : ℕ} (A : Basis m n) (t : Fin m → ℚ) (g : Table m n)

def write (i : Fin n) (z : Coeff n) (r : ℕ) : Coeff n :=
  Function.update z i (roundQ (center A t g i z) + (r : ℤ) - window i.val)

/-- One backwards loop. The out-of-rank case is unreachable from the public entry. -/
def descend : ℕ → Coeff n → ℕ → Coeff n
  | 0, z, _ => z
  | k+1, z, u =>
    if h : k < n then
      let d := leafCount k
      descend k (write A t g ⟨k,h⟩ z (u / d)) (u % d)
    else z

def decode (u : ℕ) : Coeff n := descend A t g n (fun _ => 0) u

def leaves : List (Coeff n) := (List.range (leafCount n)).map (decode A t g)

theorem count_pos (k : ℕ) : 0 < leafCount k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem split_code (ha : a < leafCount (k+1)) :
    a / leafCount k < branches k ∧ a % leafCount k < leafCount k ∧
      a / leafCount k * leafCount k + a % leafCount k = a :=
  ⟨(Nat.div_lt_iff_lt_mul (count_pos k)).mpr ha, Nat.mod_lt _ (count_pos k),
    Nat.div_add_mod' ..⟩

/-- A row-major rectangular range, with a separate range for each row. -/
theorem blocks {α : Type*} (b d : ℕ) (hd : 0 < d) (f : ℕ → ℕ → α) :
    (List.range (b*d)).map (fun u => f (u / d) (u % d)) =
      (List.range b).flatMap (fun r => (List.range d).map (f r)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul, List.range_add, List.map_append, ih, List.range_succ,
      List.flatMap_append, List.flatMap_singleton, List.map_map]
    apply congrArg (_ ++ ·)
    apply List.map_congr_left
    intro u hu
    have h := List.mem_range.mp hu
    simp only [Function.comp_apply, Nat.mul_comm b d, Nat.mul_add_div hd,
      Nat.div_eq_of_lt h, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt h]

/-- Ordered equality even on singular inputs, arbitrary tables and nonzero suffixes. -/
theorem descend_order (hk : k ≤ n) (z : Coeff n) :
    (List.range (leafCount k)).map (descend A t g k z) = (explore A t g k z).leaves := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    have lt : k < n := hk
    rw [leafCount, explore, dite_eq_left lt]
    simp only [List.flatMap_map, descend, dite_eq_left lt]
    rw [blocks (branches k) (leafCount k) (count_pos k)
      (fun r u => descend A t g k (write A t g ⟨k,lt⟩ z r) u)]
    simp only [ih lt.le]
    rfl

theorem leaves_eq :
    leaves A t g = (explore A t g n (fun _ => 0)).leaves :=
  descend_order A t g le_rfl _

theorem length_leaves : (leaves A t g).length = leafCount n := by
  rw [leaves, List.length_map, List.length_range]

theorem decode_at (ha : a < leafCount n) :
    (explore A t g n (fun _ => 0)).leaves[a]? = some (decode A t g a) := by
  rw [← leaves_eq, leaves, List.getElem?_map, List.getElem?_range ha]
  rfl

theorem mem_leaves {z : Coeff n} :
    z ∈ leaves A t g ↔ ∃ u < leafCount n, decode A t g u = z := by
  simp only [leaves, List.mem_map, List.mem_range]

theorem suffix (k : ℕ) (z : Coeff n) (u : ℕ) (j : Fin n) (hj : k ≤ j.val) :
    descend A t g k z u j = z j := by
  induction k generalizing z u with
  | zero => rfl
  | succ k ih =>
    have lt : k < n := by omega
    rw [descend, dite_eq_left lt, ih _ _ (by omega), write,
      Function.update_of_ne (show j ≠ ⟨k,lt⟩ by intro e; have : j.val = k := congrArg Fin.val e; omega)]

theorem coordinate (i : Fin n) (z : Coeff n) (u : ℕ) :
    descend A t g (i.val+1) z u i =
      roundQ (center A t g i z) + (↑(u / leafCount i.val) : ℤ) - window i.val := by
  rw [descend, dite_eq_left i.isLt, suffix _ _ _ _ _ _ _ le_rfl, write, Function.update_self]

/-- The digit can be recovered by reading the coordinate fixed at that step. -/
theorem descend_injective (hk : k ≤ n) (z : Coeff n) {u v : ℕ}
    (hu : u < leafCount k) (hv : v < leafCount k)
    (he : descend A t g k z u = descend A t g k z v) : u = v := by
  induction k generalizing z u v with
  | zero => rw [leafCount] at hu hv; omega
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    have eq := congrFun he i
    rw [coordinate A t g i, coordinate A t g i] at eq
    have hd : u / leafCount k = v / leafCount k := by
      change (roundQ _ + (↑(u / leafCount k) : ℤ) - _) =
        (roundQ _ + (↑(v / leafCount k) : ℤ) - _) at eq
      omega
    obtain ⟨_, hu', eu⟩ := split_code hu
    obtain ⟨_, hv', ev⟩ := split_code hv
    simp only [descend, dite_eq_left (show k < n from hk),
      hd] at he
    have hm := ih (by omega) _ hu' hv' he
    exact eu.symm.trans (by rw [hd, hm, ev])

theorem leaves_nodup : (leaves A t g).Nodup := by
  apply List.Nodup.map_on _ List.nodup_range
  intro u hu v hv he
  exact descend_injective A t g le_rfl _ (List.mem_range.mp hu) (List.mem_range.mp hv) he

#print axioms write
#print axioms descend
#print axioms decode
#print axioms leaves
#print axioms count_pos
#print axioms split_code
#print axioms blocks
#print axioms length_leaves
#print axioms mem_leaves
#print axioms suffix
#print axioms coordinate
#print axioms descend_injective
#print axioms descend_order
#print axioms decode_at
#print axioms leaves_nodup

end CVPRelease.MixedRadix
