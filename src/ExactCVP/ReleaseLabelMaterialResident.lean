import ExactCVP.ReleaseLabelMaterialWords

namespace CVPRelease.LabelMaterial

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)
open RSA.Machine.Primitives (coinFree)

open Edge (RegionFits tableView rowView)

variable {W : Window} {s z : Memory} {u r m n w : ℕ} {b : Bases}
  {A : IntTable u n} {h : Fin n → ℤ} {ids : Pairs r u}

variable {P : Program} {t : State} {H L : ℕ}

/-- Validity of the two signed words in each payload, including nonnegativity. -/
def InRange (s : Memory) (p r u : ℕ) : Prop :=
  ∀ i : Fin r, (0 ≤ s (p+i.val*2) ∧ s (p+i.val*2) < (u : ℤ)) ∧
    (0 ≤ s (p+i.val*2+1) ∧ s (p+i.val*2+1) < (u : ℤ))

def readIds (s : Memory) (p r u : ℕ) (v : InRange s p r u) : Pairs r u :=
  fun i => (⟨(s (p+i.val*2)).toNat, by have := (v i).1; omega⟩,
    ⟨(s (p+i.val*2+1)).toNat, by have := (v i).2; omega⟩)

theorem readIds_at {p : ℕ} (v : InRange s p r u) : IdsAt s p (readIds s p r u v) :=
  fun i => ⟨(Int.toNat_of_nonneg (v i).1.1).symm, (Int.toNat_of_nonneg (v i).2.1).symm⟩

/-- Only the first target is read. The unused field can be varied arbitrarily. -/
def clearedView (s : Memory) (b : Bases) (m n : ℕ) (other : Fin m → ℤ) : Twice.Cleared m n :=
  ⟨tableView s b.matrix m n, rowView s b.target m, other⟩

structure Resident (b : Bases) (u r m n w : ℕ) (s : Memory) : Prop where
  args : Args b r m n s
  valid : InRange s b.ids r u
  rows : RegionFits s b.rows (u*n) w
  shift : RegionFits s b.shift n w
  matrix : RegionFits s b.matrix (m*n) w
  target : RegionFits s b.target m w

theorem Resident.entry (v : Resident b u r m n w s) (other : Fin m → ℤ) :
    Entry b (clearedView s b m n other) (tableView s b.rows u n) (rowView s b.shift n)
      (readIds s b.ids r u v.valid) s :=
  ⟨⟨v.args.toGatherArgs, fun _ _ => rfl, fun _ => rfl, readIds_at v.valid⟩,
    v.args.num, v.args.base, v.args.target, v.args.mid, v.args.delta,
    fun _ _ => rfl, fun _ => rfl⟩

theorem Resident.bounds (v : Resident b u r m n w s) (other : Fin m → ℤ) :
    Bounds w (clearedView s b m n other) (tableView s b.rows u n) (rowView s b.shift n) :=
  ⟨v.rows.rows, fun j => v.shift _ j.isLt, v.matrix.rows, fun j => v.target _ j.isLt⟩

/-- The postcondition is a view of the entry memory. No source table,
product, difference, key, score or order witness is passed to this theorem. -/
theorem from_memory (l : Layout (window H u n w) b u r m n) (v : Resident b u r m n w t.mem)
    (live : t.halted = false) (code : At P t.pc (materialProgram t.pc)) (limit : t.pc+146 ≤ L) :
    ∃ z, Returned (window H u n w) L P t z 146 (ticks r m n) (writes b r m n) ∧
      Result b (clearedView t.mem b m n 0) (tableView t.mem b.rows u n) (rowView t.mem b.shift n)
        (readIds t.mem b.ids r u v.valid) z.mem ∧
      z.time ≤ t.time + bitCost H L u r m n w ∧
      ∀ k ≤ ticks r m n, ∀ y ∈ (run P k t).support,
        IdsAt y.mem b.ids (readIds t.mem b.ids r u v.valid) := by
  obtain ⟨z, ret, res, time, pre⟩ := material_bit_cost l (v.entry 0) (v.bounds 0) live code limit
  exact ⟨z, ret, res, time, fun k hk y hy => (pre k hk y hy).input.pairs⟩

#print axioms readIds_at
#print axioms from_memory

end CVPRelease.LabelMaterial
