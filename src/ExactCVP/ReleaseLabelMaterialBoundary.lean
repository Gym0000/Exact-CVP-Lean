import ExactCVP.ReleaseLabelMaterialResident

namespace CVPRelease.LabelMaterial

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)
open RSA.Machine.Primitives (coinFree)

variable {W : Window} {s z : Memory} {u r m n w : ℕ} {b : Bases}
  {A : IntTable u n} {h : Fin n → ℤ} {ids : Pairs r u}
  {C : Twice.Cleared m n}

/-- Both scans pay only for their initial blocks and exits at zero length. -/
theorem empty (l : Layout W b u 0 m n) (d : Entry b C A h (fun i : Fin 0 => Fin.elim0 i) s)
    (a : Bounds w C A h) (wide : width u n w ≤ W.width) :
    Runs W materialText s 10 (writes b 0 m n) (fun z =>
      Entry b C A h (fun i : Fin 0 => Fin.elim0 i) z ∧ ∀ i, 256 < i → z i = s i) := by
  obtain ⟨_, path, res⟩ := material_exact l d a wide
  rw [(rate ..).1, Nat.zero_mul, Nat.add_zero] at path
  refine path.runs ⟨⟨res.material.input, res.original⟩, ?_⟩
  intro i hi
  apply path.frame
  simp only [writes_eq, Finset.mem_union, scratch_cells, gathered, vectors, both, products,
    mem_rg, Nat.zero_mul, Nat.add_zero]
  omega

/-- A length-zero fold still emits one key per occurrence. Products of
empty rows are zero, while the target correction is paid in full. -/
theorem no_columns {B : IntTable u 0} {v : Fin 0 → ℤ} {D : Twice.Cleared m 0}
    (l : Layout W b u r m 0) (d : Entry b D B v ids s) (a : Bounds w D B v)
    (wide : width u 0 w ≤ W.width) :
    Runs W materialText s (10+r*(m*42+61)) (writes b r m 0) (fun z =>
      IdsAt z b.ids ids ∧ (∀ i : Fin r, z (b.label+i.val) = 0) ∧
      (∀ (i : Fin r) (j : Fin m), z (b.mid+i.val*m+j.val) = -(2*D.first j) ∧
        z (b.delta+i.val*m+j.val) = 0)) := by
  obtain ⟨_, path, res⟩ := material_exact l d a wide
  rw [(rate ..).1] at path
  simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero] at path
  refine path.runs ⟨res.material.input.pairs, ?_, ?_⟩
  · intro i
    exact (res.material.label i).trans (pack_end _)
  · intro i j
    rw [res.mid i j, res.delta i j]
    simp [mids, deltas, Twice.Cleared.W', Twice.Cleared.Z', Twice.Cleared.image_eq]

/-- No product buffers are required to have positive length. -/
theorem no_rows {D : Twice.Cleared 0 n} (l : Layout W b u r 0 n) (d : Entry b D A h ids s)
    (a : Bounds w D A h) (wide : width u n w ≤ W.width) :
    Runs W materialText s (10+r*(21*n+61)) (writes b r 0 n) (Material b A h ids) := by
  obtain ⟨_, path, res⟩ := material_exact l d a wide
  rw [(rate ..).1] at path
  simp only [Nat.zero_mul, Nat.zero_add] at path
  exact path.runs res.material

theorem zero_pack (n k : ℕ) : pack (fun _ : Fin n => 0) k = 0 := by
  by_cases hk : k < n
  · rw [pack_unfold, dite_eq_left hk, zero_pack n (k+1)]
    norm_num
  · rw [pack_unfold, dite_eq_right hk]
termination_by n-k

theorem Result.diagonal (d : Result b C A h ids z) (i : Fin r)
    (eq : (ids i).1 = (ids i).2) :
    z (b.label+i.val) = 0 ∧ (∀ j : Fin n, z (b.minus+i.val*n+j.val) = 0) ∧
      ∀ j : Fin m, z (b.delta+i.val*m+j.val) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [d.material.label, keys]
    change pack (fun j => A (ids i).1 j - A (ids i).2 j) 0 = 0
    simp only [eq, sub_self]
    exact zero_pack n 0
  · intro j
    rw [d.material.minus]
    simp [diffs, eq]
  · intro j
    rw [d.delta]
    simp [deltas, Twice.Cleared.Z', Twice.Cleared.image_eq, eq]

#print axioms empty
#print axioms no_columns
#print axioms no_rows
#print axioms Result.diagonal

end CVPRelease.LabelMaterial
