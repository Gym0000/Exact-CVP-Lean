import ExactCVP.ReleaseScaledWeightsSeries

/-!
# Arbitrary placement on a rebased Gram table

All sizes used here are proof parameters. In particular the determinant
bound prices the resident projection without charging or assuming a second
computation of the projection.
-/

namespace CVPRelease.ScaledWeights

open LinftySVP.Algorithm (Memory bits State Program)
open LinftySVP.Algorithm.Structured (At)
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib.Compose (Runs)
open GramCore (Column Data)
open GramRebase (projected scale)
open Spec (Basis Coeff)
open WeightJoin (Entry scoreBase limit ticks writes text program precision width window Execution)
open CVPBase RationalChart

variable {m l h N p k b w e f d r n Y L : ℕ} {y v : Column m} {D S : ℤ} {Q : ℚ}
    {W : Window} {u : Memory} {P : Program} {s : State} {t : Fin m → ℚ}

/-- Place a proof for the fixed text with the exact input as the prefix invariant. -/
theorem place {M : Split.IntTable m h} {Z : Split.IntTable N h} {post : Memory → Prop}
    (high : 258 ≤ p) (entry : Entry p M v Z S Q b s.mem)
    (proof : Runs (window (scoreBase p m h N) N w m h e f b)
      text s.mem (ticks m h N b) (writes (scoreBase p m h N) N) post)
    (live : s.halted = false) (code : At P s.pc (program s.pc)) :
    ∃ z j, Execution P s z j p m h N w e f b post (Entry p M v Z S Q b) := by
  obtain ⟨z, j, call⟩ := WeighAll.charged WeightJoin.clean live proof
    (keep := Entry p M v Z S Q b) (fun _ fr => entry.keep high fr)
  exact ⟨z, j, code, call⟩

/-- Logical widths for the basis and target before the cut. -/
def basisBits (X : Data m l) (y : Column m) :=
  max (WeightJoin.tableBits X) (WeightJoin.rowBits y)

theorem basis_small (X : Data m l) (y : Column m) : GramRAM.Small (basisBits X y) X y :=
  ⟨WeightJoin.table_bound _ (le_max_left ..), WeightJoin.row_bound _ (le_max_right ..)⟩

/-- The Gram determinant contributes at most `GramActual.field m l L` bits,
and the resident multiplier contributes at most `e` more. -/
theorem cut_bounds {X : Data m l} {B : Basis m l} {zs : List (Coeff (l-k))}
    (rep : GramRebase.Represents X y D B t) (full : LinearIndependent ℚ B.col)
    (small : GramRAM.Small L X y) (hd : bits D ≤ e) (hz : Edge.FitsTable Y zs.get)
    (hq : ScalarBounds.ratBits Q ≤ f) :
    let g := GramActual.field m l L
    Bounds (projected X y k) (GramCore.run X y k).target zs.get (scale X y D k) Q
      (g+Y) (g+e) f := by
  have fit := GramActual.fits (rep.independent full) small k
  exact ⟨fun i j => (fit.2.1 (Pick.offset k j) i).trans (Nat.le_add_right ..),
    fun i => (fit.2.2 i).trans (Nat.le_add_right ..),
    fun i j => (hz i j).trans (Nat.le_add_left ..),
    (LinftySVP.Algorithm.bits_mul_bound ..).trans (Nat.add_le_add fit.1 hd), hq⟩

/-- Precisely the eight header words and three input arrays of WeightJoin. -/
abbrev Input (p : ℕ) (X : Data m l) (y : Column m) (D : ℤ) (k : ℕ)
    (xs : List (Coeff (l-k))) (Q : ℚ) (b : ℕ) :=
  Entry p (projected X y k) (GramCore.run X y k).target xs.get (scale X y D k) Q b

abbrev Output (p : ℕ) (X : Data m (15*d+r)) (y : Column m) (D : ℤ)
    (A : Basis m (15*d+r)) (t : Fin m → ℚ) (k : ℕ)
    (xs : List (Coeff (15*d+r-k))) (ne : 0 < xs.length) (Q : ℚ) (n : ℕ) :=
  SeriesResult p A t k xs ne Q n (projected X y k) (GramCore.run X y k).target (scale X y D k)

variable {X : Data m (15*d+r)} {A : Basis m (15*d+r)} {xs : List (Coeff (15*d+r-k))}

theorem series_placed {M : Split.IntTable m (15*d+r-k)}
    (c : Common M v S (Projector.image A k) (projectOff A k t))
    (ne : 0 < xs.length) (hq : 0 < Q) (high : 258 ≤ p)
    (size : Bounds M v xs.get S Q w e f)
    (entry : Entry p M v xs.get S Q (precision xs.length n) s.mem)
    (live : s.halted = false) (code : At P s.pc (program s.pc)) :
    ∃ z j, Execution P s z j p m (15*d+r-k) xs.length w e f (precision xs.length n)
      (SeriesResult p A t k xs ne Q n M v S)
      (Entry p M v xs.get S Q (precision xs.length n)) :=
  place high entry (series_runs c ne hq high le_rfl size le_rfl entry) live code

/-- Use any caller window satisfying the physical limits. -/
theorem cut_runs (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (hk : k ≤ 15*d+r)
    (ne : 0 < xs.length) (hq : 0 < Q) (high : 258 ≤ p)
    (top : limit (scoreBase p m (15*d+r-k) xs.length) xs.length ≤ W.hi)
    (size : Bounds (projected X y k) (GramCore.run X y k).target xs.get (scale X y D k) Q w e f)
    (wide : width w m (15*d+r-k) e f (precision xs.length n) ≤ W.width)
    (entry : Input p X y D k xs Q (precision xs.length n) u) :
    Runs W text u (ticks m (15*d+r-k) xs.length (precision xs.length n))
      (writes (scoreBase p m (15*d+r-k) xs.length) xs.length)
      (Output p X y D A t k xs ne Q n) :=
  series_runs (at_cut rep full hk) ne hq high top size wide entry

/-- A composable call with the actual widths of the three input arrays. -/
theorem of_input (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (hk : k ≤ 15*d+r)
    (ne : 0 < xs.length) (hq : 0 < Q) (high : 258 ≤ p)
    (entry : Input p X y D k xs Q (precision xs.length n) u) :
    let h := 15*d+r-k
    let N := xs.length
    let o := scoreBase p m h N
    let b := precision N n
    let w := inputBits (projected X y k) (GramCore.run X y k).target xs.get
    let W := window o N w m h (bits (scale X y D k)) (ScalarBounds.ratBits Q) b
    Runs W text u (ticks m h N b) (writes o N) (Output p X y D A t k xs ne Q n) := by
  intro h N o b w W
  exact cut_runs (W := W) rep full hk ne hq high le_rfl (input_bounds ..) le_rfl entry

/-- Uniform prices from bounds on X, y, D, the children and the variance. -/
theorem placed (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (hk : k ≤ 15*d+r)
    (ne : 0 < xs.length) (hq : 0 < Q) (high : 258 ≤ p)
    (small : GramRAM.Small L X y) (hd : bits D ≤ e) (hz : Edge.FitsTable Y xs.get)
    (hf : ScalarBounds.ratBits Q ≤ f)
    (entry : Input p X y D k xs Q (precision xs.length n) s.mem)
    (live : s.halted = false) (code : At P s.pc (program s.pc)) :
    let g := GramActual.field m (15*d+r) L
    ∃ z j, Execution P s z j p m (15*d+r-k) xs.length (g+Y) (g+e) f (precision xs.length n)
      (Output p X y D A t k xs ne Q n) (Input p X y D k xs Q (precision xs.length n)) :=
  series_placed (at_cut rep full hk) ne hq high (cut_bounds rep full small hd hz hf) entry live code

#print axioms basisBits
#print axioms basis_small
#print axioms cut_bounds
#print axioms place
#print axioms series_placed
#print axioms cut_runs
#print axioms of_input
#print axioms placed

end CVPRelease.ScaledWeights
