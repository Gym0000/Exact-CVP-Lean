import ExactCVP.ReleaseRawCachePlaced

/-! # Reading the returned words and transporting the flag header -/

namespace CVPRelease.RawCache

open LinftySVP.Algorithm (Memory)
open RSA.RAM.Lib.Compose (mem_rg)
open GramCore (Data Column basis)
open Spec (Basis)

variable {x u f m n w : ℕ} {D : ℤ} {s v : Memory} {X : Data m n} {y : Column m}
  {A : Basis m n} {b : Fin m → ℚ}

/-- The rank and the start of the table are both taken from the return memory.
The type index only specifies which finite set the client is indexing. -/
def coefficients (v : Memory) (n : ℕ) : Backsolve.Table n :=
  fun i j => v ((v 231).toNat + i.val * (v 230).toNat + j.val)

/-- The products with the original target immediately follow the square. -/
def rhs (v : Memory) (n : ℕ) : Backsolve.Vec n :=
  fun i => v (CacheRAM.targets (v 231).toNat (v 230).toNat + i.val)

theorem of_flag_layout {L : ℕ} {a : FlagLayout.Bases} (h : FlagLayout.Layout L m n a) :
    Layout a.cols a.change a.free m n :=
  ⟨h.colsHigh, by rw [Nat.succ_mul]; exact h.matrix, h.transformation⟩

namespace Output

variable (h : Output x u f D X y w s v)
include h

theorem stored :
    coefficients v n = (GramRebase.cache D X y).entries ∧
    rhs v n = (GramRebase.cache D X y).target := by
  constructor
  · funext i j
    simp only [coefficients, h.rank, h.cache, Int.toNat_natCast]
    exact h.materialized.entries i j
  · funext i
    simp only [rhs, h.rank, h.cache, Int.toNat_natCast]
    exact h.materialized.target i

/-- Even without naming a rational instance, the stored ratios are those of
the integer basis and its original target. D does not occur in either ratio. -/
theorem integerTarget (ind : LinearIndependent ℚ (basis X).col) :
    Backsolve.Target (coefficients v n) (rhs v n) (basis X) (GramCore.cast y) := by
  rw [h.stored.1, h.stored.2]
  have rep : GramRebase.Represents X y 1 (basis X) (GramCore.cast y) :=
    ⟨by decide, fun _ => by simp, by simp⟩
  exact rep.read ind

/-- A client with a common-scale representation can use the words directly
as the Backsolve matrix and right-hand side in the represented rational basis. -/
theorem backsolve (rep : GramRebase.Represents X y D A b)
    (ind : LinearIndependent ℚ (basis X).col) :
    Backsolve.Target (coefficients v n) (rhs v n) A b := by
  rw [h.stored.1, h.stored.2]
  apply rep.read
  rw [show (basis X).col = fun i => (D : ℚ) • A.col i from funext rep.point] at ind
  exact (LinearIndependent.units_smul_iff A.col
    (fun _ => Units.mk0 (D : ℚ) (Int.cast_ne_zero.mpr rep.pos.ne'))).mp ind

/-- Every coefficient column for the next pass is determined by the stored matrix. -/
theorem reduction (rep : GramRebase.Represents X y D A b)
    (ind : LinearIndependent ℚ (basis X).col) :
    Backsolve.change (coefficients v n) = (CVPBase.lllReducePass A).2 :=
  Backsolve.change_eq (h.backsolve rep ind).data

/-- The transform is preserved without any bound on its entries. -/
theorem transform (lay : Layout x u f m n) {U : Tiny.Change n} (old : Edge.TableAt s u U) :
    Edge.TableAt v u U := by
  have lo := lay.high
  have hu := lay.columns
  have top := lay.transform
  intro i j
  have addr := mem_rg.mp (Edge.row_mem u i j)
  exact (h.high _ (by omega) (by omega)).trans (old i j)

/-- Reuse the previous header metadata, replacing just the three current bases.
The allocation limit for the next computation is available separately in 232. -/
theorem flag_header {c : CVP.Parameters.Schedule} {L i : ℕ} {old : FlagLayout.Bases}
    (prev : FlagLayout.Header c L m n D old i s) :
    FlagLayout.Header c L m n D ⟨x,u,f⟩ i v := by
  have keep (j : ℕ) (hj : (240 ≤ j ∧ j ≤ 243) ∨ (247 ≤ j ∧ j ≤ 255)) :
      v j = s j := h.header _ (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨(keep 240 (by decide)).trans prev.rank, (keep 241 (by decide)).trans prev.rows,
    (keep 242 (by decide)).trans prev.length, (keep 243 (by decide)).trans prev.den,
    h.cols, h.change, h.free, (keep 247 (by decide)).trans prev.index,
    (keep 248 (by decide)).trans prev.left, (keep 249 (by decide)).trans prev.main,
    (keep 250 (by decide)).trans prev.source, (keep 251 (by decide)).trans prev.divisor,
    (keep 252 (by decide)).trans prev.saving, (keep 253 (by decide)).trans prev.width,
    (keep 254 (by decide)).trans prev.one, (keep 255 (by decide)).trans prev.zero⟩

end Output

#print axioms coefficients
#print axioms rhs
#print axioms of_flag_layout
#print axioms Output.stored
#print axioms Output.integerTarget
#print axioms Output.backsolve
#print axioms Output.reduction
#print axioms Output.transform
#print axioms Output.flag_header

end CVPRelease.RawCache
