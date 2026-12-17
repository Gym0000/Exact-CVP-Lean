module

public import CVP.FixedTree
public import CVP.IntegerAveraging

/-!
# Integer inputs for the fixed-slot tree

The root uses parity to find opposite-side candidates and residues modulo
four to keep the earliest item on each side. The higher keys are supplied
by the basis of each intermediate lattice.
-/

@[expose] public section
namespace CVP.IntegerTree
open IntegerAveraging RootMatch PairStream

variable {n m : ℕ}

def rules (key : ℕ → Vec n → Vec n) : Rules (Vec n) (Vec n) where
  key j x := if j = 0 then digits 2 x else key j x
  combine _ x y := midpoint x y

/-- The parity check is included explicitly so that the matching rule
is valid on arbitrary pairs of signed coefficient vectors. -/
def target (x a b : Vec n) : Prop :=
  digits 2 a = digits 2 b ∧ digits 2 (midpoint a b) = digits 2 x

instance (x : Vec n) : DecidableRel (target x) := fun a b => by
  unfold target
  infer_instance

theorem match_iff {x a b a' b' : Vec n} (h : target x a b) (h' : target x a' b') :
    digits 4 a = digits 4 a' ↔ digits 4 b = digits 4 b' := by
  have eq := midpoint_exact _ _ h.1
  have eq' := midpoint_exact _ _ h'.1
  have ma := (digits_eq_iff ..).mp h.2
  have mb := (digits_eq_iff ..).mp h'.2
  rw [digits_eq_iff, digits_eq_iff]
  exact ⟨cong4_match_right eq ma eq' mb,cong4_match_left eq ma eq' mb⟩

theorem root_matching (key : ℕ → Vec n → Vec n) (xs : List (Record m (Vec n)))
    (k : RootKey m (Vec n)) (x : Vec n) :
    let success := (atKey k (FixedTree.edges (rules key) (digits 4) xs)).filter
      fun p => decide (target x p.1 p.2)
    (success.map fun p => digits 4 p.1).Nodup ∧ (success.map fun p => digits 4 p.2).Nodup :=
  FixedTree.success_keys (rules key) (digits 4) xs k (target x)
    (fun _ _ _ _ h h' => match_iff h h')

theorem midpoint_bound (x y : Vec n) (B : ℕ) (i : Fin n)
    (hx : |x i| ≤ (B:ℤ)) (hy : |y i| ≤ (B:ℤ)) : |midpoint x y i| ≤ (B:ℤ) := by
  have h := midpoint_bounds x y i
  rw [abs_le] at hx hy ⊢
  omega

end CVP.IntegerTree
