import ExactCVP.ReleaseIncumbentPrice

/-! # Exact input width as a specification parameter

The envelope can always be instantiated. The program itself never
scans the tables to find the width, and needs no width descriptor.
-/

namespace CVPRelease.Incumbent

open CVP.Checks.AVW.Minimum (Coord)
open CVP.Checks.AVW.Vectors (TripleIndex)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)

variable {a b c d T X Y Z w : ℕ} {W : Window} {m u : Memory}
    {J : Split.IntInput a b c d} {g : Split.BlockId a b c T}
    {p : TripleIndex a b c} {q : Option (TripleIndex a b c)} {o : Option (Coord T)}

open VerifyBlock (bitCount bitCount_eq)

def largest {n : ℕ} (f : Fin n → ℕ) : ℕ := (List.ofFn f).foldr Nat.max 0

theorem largest_le {n : ℕ} (f : Fin n → ℕ) :
    largest f ≤ w ↔ ∀ i, f i ≤ w := by
  have aux (xs : List ℕ) : xs.foldr Nat.max 0 ≤ w ↔ ∀ x ∈ xs, x ≤ w := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldr_cons,List.forall_mem_cons,← ih]
      exact max_le_iff
  rw [largest,aux]
  simp [List.mem_ofFn]

def tableWidth (A : Split.IntTable a d) :=
  largest fun i => largest fun j => bitCount (A i j).natAbs

theorem tableWidth_le (A : Split.IntTable a d) :
    tableWidth A ≤ w ↔ Edge.FitsTable w A := by
  simp only [tableWidth,largest_le,bitCount_eq]
  rfl

def rowWidth (J : Split.IntInput a b c d) :=
  max (tableWidth J.x) (max (tableWidth J.y) (tableWidth J.z))

theorem rowWidth_le : rowWidth J ≤ w ↔ Fits J w := by
  rw [rowWidth,max_le_iff,max_le_iff,tableWidth_le,tableWidth_le,tableWidth_le]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.x,h.y,h.z⟩⟩

theorem row_fit (J : Split.IntInput a b c d) : Fits J (rowWidth J) := rowWidth_le.mp le_rfl

theorem rowWidth_empty (J : Split.IntInput a b c 0) : rowWidth J = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [rowWidth_le]
  constructor <;> intro i j <;> exact Fin.elim0 j

/-- The maximum is over magnitude bits of original signed words only. -/
theorem region_width (h : Rows J X Y Z m) : rowWidth J ≤ w ↔
    Edge.RegionFits m X (a*d) w ∧ Edge.RegionFits m Y (b*d) w ∧ Edge.RegionFits m Z (c*d) w := by
  have view {n P : ℕ} {A : Split.IntTable n d} (table : Edge.TableAt m P A) :
      Edge.FitsTable w A ↔ Edge.RegionFits m P (n*d) w := by
    constructor
    · intro fit k hk
      let i : Fin (n*d) := ⟨k,hk⟩
      have eq : m (P+k) = A i.divNat i.modNat := (Edge.tableAt_iff_flat.mp table) i
      rw [eq]
      exact fit _ _
    · intro fit i j
      rw [← table i j, Nat.add_assoc]
      exact fit _ (Edge.flat_bound ..)
  rw [rowWidth_le,← view h.x,← view h.y,← view h.z]
  exact ⟨fun f => ⟨f.x,f.y,f.z⟩,fun f => ⟨f.1,f.2.1,f.2.2⟩⟩

theorem budget_polynomial (a b c d T X Y Z w pc : ℕ) :
    let A := a.size+b.size+c.size+d.size+T.size+X.size+Y.size+Z.size+pc.size+8
    budget a b c d T X Y Z w pc =
      ⟨14*d+45, (1+3*A+(2*w+A+6)^2)*(14*d+45)⟩ := by
  rw [budget,addrWidth_eq]
  rfl

#print axioms rowWidth
#print axioms row_fit
#print axioms region_width
#print axioms budget_polynomial

end CVPRelease.Incumbent
