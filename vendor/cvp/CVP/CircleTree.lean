module

public import CVP.LayerInvariant
public import CVP.LeafRoute
import Mathlib.Data.List.OfFn

/-!
# Exact integer averaging in a stopped circular tree

The certificate for an output uses only values from the inspected prefix.
It records the layer, matching key and exact sum at every fork. Its leaves
need not identify distinct occurrences or reconstruct the matching history.
-/

@[expose] public section
namespace CVP.FixedTree

open PairStream

/-- Replaying precisely the inspected slots reproduces all three components,
including a possibly truncated final burst. -/
theorem limited_take_inspected {α κ ι : Type*} {m : ℕ} [DecidableEq κ] [DecidableEq ι]
    (R : Rules α κ) (fine : α → ι) (B : ℕ) (s : State m α κ ι)
    (xs : List (Record m α)) :
    limited R fine B s (xs.take (limited R fine B s xs).1) = limited R fine B s xs := by
  induction xs generalizing B s with
  | nil => simp
  | cons a xs ih =>
    cases B with
    | zero => rfl
    | succ B => simp only [limited, List.take_succ_cons, ih]

end CVP.FixedTree

namespace CVP.CircleTree
open BinaryFiber BinaryHist CircleKeys IntegerAveraging

variable {G : Type*} [AddCommGroup G] {d m n : ℕ}
    (e : G ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (M : Maps (15*d) m)
    (b : G ≃+ Vec n) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)

/-- The root uses ordinary parity. Positive levels use the sheared residues. -/
def rules := IntegerTree.rules (vectorKey e M b order)

def Bounded (H : ℕ) (x : Vec n) : Prop := ∀ i, |x i| ≤ (H : ℤ)

/-- A full binary derivation from layer `J` to layer `j`. The same coordinate
bound applies at the leaves, at every intermediate node and at the root. -/
inductive Derivation (J H : ℕ) (src : Vec n → Prop) : ℕ → Vec n → Prop
  | leaf {x : Vec n} (source : src x) (mem : b.symm x ∈ level e M J)
      (bound : Bounded H x) : Derivation J H src J x
  | fork {j : ℕ} {x y : Vec n}
      (left : Derivation J H src (j+1) x) (right : Derivation J H src (j+1) y)
      (key : (rules e M b order).key j x = (rules e M b order).key j y)
      (mem : b.symm (midpoint x y) ∈ level e M j)
      (sum : x + y = midpoint x y + midpoint x y)
      (bound : Bounded H (midpoint x y)) : Derivation J H src j (midpoint x y)

variable {e M b order} {J H j : ℕ} {src : Vec n → Prop} {x y : Vec n}

theorem Derivation.facts (h : Derivation e M b order J H src j x) :
    b.symm x ∈ level e M j ∧ Bounded H x := by
  cases h with
  | leaf _ hm hb => exact ⟨hm,hb⟩
  | fork _ _ _ hm _ hb => exact ⟨hm,hb⟩

/-- Equality of the keys actually used by the tree suffices for exact
division. At zero the key is parity, independent of the shear. -/
theorem Derivation.combine (hx : Derivation e M b order J H src (j+1) x)
    (hy : Derivation e M b order J H src (j+1) y)
    (hk : (rules e M b order).key j x = (rules e M b order).key j y) :
    Derivation e M b order J H src j ((rules e M b order).combine j x y) := by
  have h : b.symm (midpoint x y) ∈ level e M j ∧ x + y = midpoint x y + midpoint x y := by
    by_cases hj : j = 0
    · subst j
      rw [level_zero]
      exact ⟨AddSubgroup.mem_top _, midpoint_exact x y hk⟩
    · apply vector_midpoint e M b order j x y hy.facts.1
      simpa only [rules, IntegerTree.rules, ite_eq_right hj] using hk
  exact .fork hx hy hk h.1 h.2 (fun i =>
    IntegerTree.midpoint_bound x y H i (hx.facts.2 i) (hy.facts.2 i))

/-- Flattening the witness gives an exact dyadic average, with multiplicity.
This count concerns the derivation, not the number of distinct source slots. -/
theorem Derivation.leaf_sum (h : Derivation e M b order J H src j x) :
    j ≤ J ∧ ∃ zs : List (Vec n), (∀ z ∈ zs, src z) ∧
      zs.length = 2^(J-j) ∧ zs.sum = (2^(J-j) : ℕ) • x := by
  induction h with
  | @leaf x hs _ _ =>
    exact ⟨le_rfl, [x], by simpa using hs, by simp, by simp⟩
  | @fork j x y _ _ _ _ hsum _ ihx ihy =>
    obtain ⟨hj, u, hu, lu, su⟩ := ihx
    obtain ⟨_, v, hv, lv, sv⟩ := ihy
    have hj' : J-j = J-(j+1)+1 := by omega
    refine ⟨by omega, u ++ v, ?_, ?_, ?_⟩
    · intro z hz
      exact (List.mem_append.mp hz).elim (hu z) (hv z)
    · rw [List.length_append, lu, lv, hj', pow_succ, Nat.mul_two]
    · rw [List.sum_append, su, sv, ← smul_add, hsum, smul_add, hj', pow_succ,
        Nat.mul_two, add_smul]

variable (e M b order)

/-- The fixed-tree invariant applied to records from a common leaf layer. -/
theorem capped_derivation {W : ℕ} (J H B : ℕ) (src : Vec n → Prop)
    (xs : List (PairStream.Record W (Vec n)))
    (hx : ∀ a ∈ xs, a.inner.length + 1 = J ∧ src a.value ∧
      b.symm a.value ∈ level e M J ∧ Bounded H a.value) :
    ∀ z ∈ FixedTree.capped (rules e M b order) (digits 4) B xs,
      Derivation e M b order J H src 0 z ∧ Bounded H z := by
  have leaves (a) (ha : a ∈ xs) :
      Derivation e M b order J H src (a.inner.length + 1) a.value := by
    obtain ⟨hj, hs, hm, hb⟩ := hx a ha
    rw [hj]
    exact .leaf hs hm hb
  intro z hz
  have h := FixedTree.output_preserves (rules e M b order)
    (Derivation e M b order J H src) (fun _ _ _ => Derivation.combine)
    (digits 4) xs leaves B z hz
  exact ⟨h, h.facts.2⟩

variable {W N D T : ℕ}

/-- Source values seen among the first `k` slots of a given order. -/
def Seen {S : Type*} (val : S → Vec n) (addr : Fin T ≃ S) (π : Equiv.Perm (Fin T))
    (k : ℕ) (z : Vec n) : Prop :=
  ∃ i : Fin T, i.val < k ∧ val (addr (π i)) = z

/-- Only the inspected prefix needs to satisfy the leaf hypotheses, even
when the final burst is cut short. -/
theorem inspected_derivation_of_prefix (val : Leaf W N (D+1) → Vec n)
    (addr : Fin T ≃ Leaf W N (D+1)) (π : Equiv.Perm (Fin T)) (H B : ℕ) :
    let xs := FixedTree.ordered (slotRecord val ∘ addr) π
    let r := FixedTree.limited (rules e M b order) (digits 4) B FixedTree.start xs
    (∀ i : Fin T, i.val < r.1 → b.symm (val (addr (π i))) ∈ level e M (D+1) ∧
      Bounded H (val (addr (π i)))) →
    ∀ z ∈ FixedTree.capped (rules e M b order) (digits 4) B xs,
      Derivation e M b order (D+1) H (Seen val addr π r.1) 0 z ∧ Bounded H z := by
  intro xs r hval
  have replay : FixedTree.capped (rules e M b order) (digits 4) B (xs.take r.1) =
      FixedTree.capped (rules e M b order) (digits 4) B xs := by
    unfold FixedTree.capped
    rw [show FixedTree.limited (rules e M b order) (digits 4) B FixedTree.start
      (xs.take r.1) = r from FixedTree.limited_take_inspected ..]
  rw [← replay]
  apply capped_derivation
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.mp ha
  have hr := (lt_min_iff.mp hi).1
  have ht : i < T := by simpa only [xs, FixedTree.ordered, List.length_ofFn] using
    (lt_min_iff.mp hi).2
  let k : Fin T := ⟨i, ht⟩
  simp only [xs, FixedTree.ordered, List.getElem_ofFn, Function.comp_apply, slot_depth]
  exact ⟨trivial, ⟨k, hr, rfl⟩, hval k hr⟩

theorem inspected_derivation (val : Leaf W N (D+1) → Vec n)
    (addr : Fin T ≃ Leaf W N (D+1)) (π : Equiv.Perm (Fin T)) (H B : ℕ)
    (hval : ∀ i, b.symm (val i) ∈ level e M (D+1) ∧ Bounded H (val i)) :
    let xs := FixedTree.ordered (slotRecord val ∘ addr) π
    let r := FixedTree.limited (rules e M b order) (digits 4) B FixedTree.start xs
    ∀ z ∈ FixedTree.capped (rules e M b order) (digits 4) B xs,
      Derivation e M b order (D+1) H (Seen val addr π r.1) 0 z ∧ Bounded H z :=
  inspected_derivation_of_prefix e M b order val addr π H B (fun i _ => hval (addr (π i)))

/-- Section 6 uses the original rank for padding, including in projected
calls. Here `n` is the dimension of the current coefficient vector. -/
abbrev Slots (original n d J : ℕ) :=
  Leaf (4^J) (2^(n-d+Parameters.padding original)) J

theorem budget_address (original n d J : ℕ) :
    Nonempty (Fin (Parameters.slots original n d J) ≃ Slots original n d J) :=
  ⟨(Fintype.equivFinOfCardEq (budget_slots original n d J)).symm⟩

/-- The input inventory, capped prefix, read and emission counts, and
integer certificates all concern one run in an arbitrary slot order.
The operation count here does not bound the RAM cost of a dictionary lookup. -/
theorem budget_run {original : ℕ} (a H : ℕ) (val : Slots original n d (D+1) → Vec n)
    (addr : Fin T ≃ Slots original n d (D+1)) (π : Equiv.Perm (Fin T))
    (hval : ∀ i, b.symm (val i) ∈ level e M (D+1) ∧ Bounded H (val i)) :
    let R := rules e M b order
    let B := Parameters.records original a d
    let xs := FixedTree.ordered (slotRecord val ∘ addr) π
    let r := FixedTree.limited R (digits 4) B FixedTree.start xs
    let ys := FixedTree.capped R (digits 4) B xs
    xs.length = Parameters.slots original n d (D+1) ∧
      r.1 ≤ xs.length ∧ ys = (FixedTree.outputs R (digits 4) xs).take B ∧
      ys.length = r.2.1 ∧ ys.length ≤ B ∧
      (D+1) * r.1 + ys.length ≤ (D+1) * Parameters.slots original n d (D+1) + B ∧
      ∀ z ∈ ys, Derivation e M b order (D+1) H (Seen val addr π r.1) 0 z ∧
        Bounded H z := by
  intro R B xs r ys
  have ht : T = Parameters.slots original n d (D+1) :=
    (Fintype.card_fin T).symm.trans
      ((Fintype.card_congr addr).trans (budget_slots original n d (D+1)))
  have hs := FixedTree.stopped R (digits 4) B xs
  have he : ys.length = r.2.1 := by
    simp only [ys, r, FixedTree.capped, List.length_map, hs.1, List.length_take, hs.2.1]
  refine ⟨by simpa only [xs, FixedTree.ordered, List.length_ofFn] using ht, hs.2.2.1,
    FixedTree.capped_eq .., he, he.le.trans (hs.2.1.le.trans (min_le_left ..)), ?_,
    inspected_derivation e M b order val addr π H B hval⟩
  rw [he, ← ht]
  exact FixedTree.inspected R (digits 4) (slotRecord val ∘ addr) π B (D+1)

end CVP.CircleTree
