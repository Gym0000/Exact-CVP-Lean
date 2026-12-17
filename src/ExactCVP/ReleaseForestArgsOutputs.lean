import ExactCVP.ReleaseForestArgsRecursion

/-! Capacity at the public rank type and on every supported auxiliary output. -/

namespace CVPRelease.ForestArgs

open LinftySVP.Algorithm (bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open CVP.IntegerAveraging

variable {p l n d a f i : ℕ} {x : Args} {m : Mem}

/-- The row count and the word count are separate conclusions. In particular
the row inequality retains its information in dimension zero. -/
def FitsOutput (m : ℕ → ℤ) {l : ℕ} (xs : List (Vec l)) : Prop :=
  xs.length ≤ (m 119).toNat*(m 116).toNat ∧
  (m 118).toNat + (rowWords xs).length ≤ (m 113).toNat

theorem Header.fits (h : Header x m) {xs : List (Vec x.l)} (le : xs.length ≤ x.slots) :
    FitsOutput m xs := by
  simp only [FitsOutput, h.remaining, h.limit, h.base, h.free, Int.toNat_natCast, rowWords_length]
  exact ⟨le, Nat.add_le_add_left (Nat.mul_le_mul_right x.l le) x.f⟩

/-- This also covers the dependent transport in the general-rank wrapper. -/
theorem list_fits (A : Spec.Basis p n) (y : Fin p → ℚ) (q : ℚ)
    (h : Header (listArgs n d a (Projector.step A q n).index f) m)
    {xs : List (Vec n)} (mem : xs ∈ (ForestInput.raw A y q RecPlan.fair d a 4).support) :
    FitsOutput m xs := by
  apply h.fits
  change xs.length ≤ ForestInput.count n 4 * 2^(a+19*d+4*Regime.pad n)
  rw [Regime.pad_eq]
  exact GeneralForest.length (d := d) (a := a) (R := ForestInput.count n 4) (b := 6) A y q mem

/-- Both the raw auxiliary history and its globally selected table fit,
on every tape, for an arbitrary mark width and reader. -/
theorem auxiliary_fits {B : ℕ} (A : Spec.Basis p l) (y : Fin p → ℚ) (target : ℚ)
    (h : Header (emitArgs n l i f) m) (sample : Front.Bits B → Vec l)
    (tape : TableRows.Tape l (24*Regime.logarithm n*i-1) (Regime.pad n) B
      (Cover.repetitions l (Regime.pad n) (6+Regime.logarithm n))) :
    let j := 24*Regime.logarithm n*i-1
    let w := Regime.pad n
    let b := 6+Regime.logarithm n
    let R := Cover.repetitions l w b
    let raw := TableRows.raw (TableRows.standardOrder l) j w R sample tape
    let rows := TableRows.buildAt A y target n j w b sample tape
    FitsOutput m raw ∧ rows.Sublist raw ∧ FitsOutput m rows := by
  intro j w b R raw rows
  have len : raw.length ≤ (emitArgs n l i f).slots := TableRows.raw_length _ _ _ _ _ _
  have sub : rows.Sublist raw := TableRows.rows_sublist A y target n _ _ _ _ _ _
  exact ⟨h.fits len, sub, h.fits (sub.length_le.trans len)⟩

theorem emit_fits (A : Spec.Basis p l) (y : Fin p → ℚ) (v target : ℚ)
    (h : Header (emitArgs n l (Projector.step A v n).index f) m)
    (child : List (Vec (l-(Projector.step A v n).cut.val))) {xs : List (Vec l)}
    (mem : xs ∈ (RecPlan.emit RecPlan.fair A y v target n (6+Regime.logarithm n) child).support) :
    FitsOutput m xs := by
  simp only [RecPlan.emit, PMF.monad_map_eq_map] at mem
  obtain ⟨tape, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
  exact (auxiliary_fits A y target h _ tape).2.2

end CVPRelease.ForestArgs
