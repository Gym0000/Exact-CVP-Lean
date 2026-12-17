import ExactCVP.ReleaseShearRAMBatchLoop

/-! # Descending encoding for the actual shear, with a reader at any row -/

namespace CVPRelease.ShearRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open CVP.BinaryFiber CVPBase RationalChart
variable {n k w : ℕ} {W : Window} {p : Pointers} {C : LevelReuse.Cache n}
  {T : ZM n n} {hk : k ≤ n} {m u : Memory}

theorem batch_placed {s : State} (b : BatchLayout W p n k) (wide : width n w ≤ W.width)
    (fits : ∀ i, Fits (atRow C T hk i) w) (d : BatchInput p C T hk s.mem)
    (live : s.halted = false) :
    ∃ z l, WeighAll.Charged W batchText s (batchTicks n w k) (batchWrites p.dst n k)
      (fun u => WordsAt u p.dst (tableWords C T hk))
      (fun u => BatchInput p C T hk u ∧ WeighAll.HighFrame s.mem (rg p.dst (k*rowLen n)) u)
      z l := by
  apply WeighAll.charged batch_clean live (batch_runs b wide fits d)
  intro u fr
  refine ⟨d.frame b fr, fun a hi h => fr a ?_⟩
  rw [batchWrites, mem_footprint]
  rw [mem_rg] at h
  omega

theorem table_length (C : LevelReuse.Cache n) (T : ZM n n) (hk : k ≤ n) :
    (tableWords C T hk).length = k*rowLen n := by
  rw [tableWords_eq]
  simp [List.length_flatten, List.map_ofFn, Function.comp_def, Row.length]

section Level

variable {d r a J vec : ℕ} {B : Spec.Basis a (15*d+r)} {t : Fin a → ℚ}
  {M : Maps (15*d) r} {F : LevelReuse.Cache (15*d+r)} {cut : k ≤ 15*d+r}

theorem table_eq_rows (F : LevelReuse.Cache (15*d+r)) (M : Maps (15*d) r) (J : ℕ)
    (cut : k ≤ 15*d+r) :
    tableWords F (Shear.T M J) cut = LevelReuse.rows F M J cut := by
  rw [tableWords_eq,LevelReuse.rows]
  exact congrArg List.flatten (congrArg List.ofFn (funext fun i =>
    cache_words F M J (i.rev.castLE cut)))

theorem rows_iff :
    WordsAt m p.dst (LevelReuse.rows F M J cut) ↔
      ∀ i : Fin k, WordsAt m (loc p (15*d+r) i).dst (LevelReuse.words F M J (i.castLE cut)) := by
  rw [← table_eq_rows,table_iff]
  simp only [atRow, cache_words]

theorem cache_rows (b : BatchLayout W p (15*d+r) k) (wide : width (15*d+r) w ≤ W.width)
    (fits : ∀ i, Fits (atRow F (Shear.T M J) cut i) w)
    (data : BatchInput p F (Shear.T M J) cut m) :
    Runs W batchText m (batchTicks (15*d+r) w k) (batchWrites p.dst (15*d+r) k)
      (fun u => WordsAt u p.dst (LevelReuse.rows F M J cut)) := by
  rw [← table_eq_rows]
  exact batch_runs b wide fits data

/-- The k rows are stored in descending coordinate order. Their individual
addresses can be used directly, without unpacking or permuting the table. -/
theorem level_rows (full : LinearIndependent ℚ B.col)
    (b : BatchLayout W p (15*d+r) k) (wide : width (15*d+r) w ≤ W.width)
    (sz : ∀ i, Sizes (atRow (LevelReuse.prepare B t) (Shear.T M J) cut i) w)
    (data : BatchInput p (LevelReuse.prepare B t) (Shear.T M J) cut m) :
    Runs W batchText m (batchTicks (15*d+r) w k) (batchWrites p.dst (15*d+r) k) (fun u =>
      WordsAt u p.dst (LevelReuse.rows (LevelReuse.prepare B t) M J cut) ∧
      ∀ i : Fin k, WordsAt u (loc p (15*d+r) i).dst
        (LevelReuse.words (LevelReuse.prepare B t) M J (i.castLE cut))) := by
  have all : ∀ i, Fits (atRow (LevelReuse.prepare B t) (Shear.T M J) cut i) w :=
    fun i => level_fits full (sz i)
  exact (cache_rows b wide all data).result fun _ _ h => ⟨h, rows_iff.mp h⟩

/-- Reader specialization for a live coordinate in the completed table.
Only the vector is protected in addition to the cache and matrix. -/
theorem rows_resident (full : LinearIndependent ℚ B.col)
    (b : BatchLayout W p (15*d+r) k) (wide : width (15*d+r) w ≤ W.width)
    (sz : ∀ i, Sizes (atRow (LevelReuse.prepare B t) (Shear.T M J) cut i) w)
    (data : BatchInput p (LevelReuse.prepare B t) (Shear.T M J) cut m)
    (i : Fin k) (v : Fin k → ℤ) (y : Fin (15*d+r-k) → ℤ)
    (span : Source W vec (15*d+r) p.dst (k*rowLen (15*d+r)))
    (cnt : m 248 = ((15*d+r : ℕ) : ℤ)) (rp : m 249 = ((loc p (15*d+r) i).dst : ℤ))
    (vp : m 250 = (vec : ℤ)) (coords : WordsAt m vec (vw (ChartBasis.concat (15*d+r) v y))) :
    Runs W batchText m (batchTicks (15*d+r) w k) (batchWrites p.dst (15*d+r) k) (fun u =>
      WordsAt u p.dst (LevelReuse.rows (LevelReuse.prepare B t) M J cut) ∧
      CenterRAM.LevelResident u (loc p (15*d+r) i).dst vec B M J cut t y i v) := by
  apply (level_rows full b wide sz data).result
  intro u fr done
  have high := b.dst
  have keep (l : ℕ) (lo : 248 ≤ l) (hi : l ≤ 250) : u l = m l :=
    fr _ (by rw [batchWrites, mem_footprint]; omega)
  exact ⟨done.1, LevelReuse.resident M J t full cut y i v
    ((keep _ le_rfl (by decide)).trans cnt) ((keep _ (by decide) (by decide)).trans rp)
    ((keep _ (by decide) le_rfl).trans vp) (done.2 i)
    (span.frame (by decide : 84 ≤ 100) fr List.length_ofFn coords)⟩

end Level

#print axioms batch_placed
#print axioms level_rows
#print axioms rows_resident
end CVPRelease.ShearRAM
