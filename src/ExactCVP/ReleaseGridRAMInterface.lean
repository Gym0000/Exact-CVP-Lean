import ExactCVP.ReleaseGridRAMBounds

/-! # Entry contracts and the connection to the finite solver -/

namespace CVPRelease.GridRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open Edge (ExactRun Observed Log)
open Grid (entryBits)

variable {W : Window} {P : Program} {x y z v : State} {s u : Memory}
  {m n g p d l k j : ℕ} {A : Basis m n} {log : Log}

/-- Direct use with the matrix array in the RSA library's original format. -/
theorem matrix_words (A : Basis m n) : fields A = qm A := Input.matrix_words A

theorem pair_at (data : WordsAt s p (fields A)) (i : Fin m) (j : Fin n) :
    Input.PairAt s (p+2*(i.val*n+j.val)) (A i j) := Input.matrix_pair A data i j

theorem fields_of_pairs (h : ∀ i : Fin m, ∀ j : Fin n,
    Input.PairAt s (p+2*(i.val*n+j.val)) (A i j)) : WordsAt s p (fields A) := by
  induction m generalizing p with
  | zero => simp [fields, Spec.rows, Spec.fractions]
  | succ m ih =>
    have aux (v : Fin n → ℚ) (a : ℕ) (u : List ℤ)
        (head : ∀ j : Fin n, Input.PairAt s (a+2*j.val) (v j))
        (tail : WordsAt s (a+2*n) u) :
        WordsAt s a (Spec.fractions (List.ofFn v) ++ u) := by
      clear h ih A
      induction n generalizing a with
      | zero => simpa [Spec.fractions] using tail
      | succ n step =>
        rw [List.ofFn_succ]
        change WordsAt s a ((v 0).num :: ((v 0).den : ℤ) ::
          (Spec.fractions (List.ofFn fun j : Fin n => v j.succ) ++ u))
        rw [wordsAt_cons, wordsAt_cons]
        refine ⟨(head 0).1, (head 0).2, step _ _ ?_ ?_⟩
        · intro j
          rw [show a+1+1+2*j.val = a+2*j.succ.val by simp; omega]
          exact head j.succ
        · rw [show a+1+1+2*n = a+2*(n+1) by omega]
          exact tail
    change WordsAt s p (Spec.fractions (Spec.rows fun i : Fin (m+1) => fun j : Fin n => A i j))
    rw [Wire.rows_succ, Spec.fractions, List.flatMap_append]
    refine aux (A 0) p (fields (Matrix.of fun i : Fin m => fun j : Fin n => A i.succ j)) ?_ ?_
    · intro j
      simpa using h 0 j
    · apply ih (A := Matrix.of fun i j => A i.succ j)
      intro i j
      have step := h i.succ j
      rw [Fin.val_succ, Nat.succ_mul i.val n, show p+2*(i.val*n+n+j.val) =
        p+2*n+2*(i.val*n+j.val) by omega] at step
      exact step

/-- The complete compositional interface. There is no supplied width,
height, length, seed or initial workspace. -/
theorem runs (src : 257 < p) (dst : 257 < d)
    (sep : Disjoint (rg p (2*(m*n))) (rg d (2*count m n (entryBits A))))
    (args : Args m n p d s) (data : WordsAt s p (fields A)) :
    Runs (window m n (entryBits A) p d) text s (ticks m n (entryBits A))
      (writes d (count m n (entryBits A))) (Result A p d) :=
  kernel_run (layout src dst sep) args data

/-- Adjacent placement uses only the input dimensions and the source base.
Even the proof of separation is independent of the eventual grid length. -/
theorem adjacent (src : 257 < p) (args : Args m n p (p+2*(m*n)) s)
    (data : WordsAt s p (fields A)) :
    Runs (window m n (entryBits A) p (p+2*(m*n))) text s (ticks m n (entryBits A))
      (writes (p+2*(m*n)) (count m n (entryBits A))) (Result A p (p+2*(m*n))) :=
  runs src (by omega) (apart_disjoint (.inl le_rfl)) args data

theorem placed_run (src : 257 < p) (dst : 257 < d)
    (sep : Disjoint (rg p (2*(m*n))) (rg d (2*count m n (entryBits A))))
    (args : Args m n p d x.mem) (data : WordsAt x.mem p (fields A))
    (live : x.halted = false) (here : At P x.pc (code x.pc)) :
    ∃ log z, Placed (window m n (entryBits A) p d) P x z A p d log := by
  obtain ⟨_, log, h⟩ := certificate (layout src dst sep) args data
  obtain ⟨z, _, done⟩ := h.placed live here
  exact ⟨log, z, done⟩

/-- The input can be taken from the original CVP pair table (matrix
followed by target). The target slice is untouched at every clock. -/
theorem public_run {t : Fin m → ℚ} (src : 257 < p) (dst : 257 < d)
    (sep : Disjoint (rg p (2*(m*n+m))) (rg d (2*count m n (entryBits A))))
    (args : Args m n p d s) (data : WordsAt s p ((Input.fields A t).drop 2)) :
    Runs (window m n (entryBits A) p d) text s (ticks m n (entryBits A))
      (writes d (count m n (entryBits A)))
      (fun u => Result A p d u ∧ WordsAt u p ((Input.fields A t).drop 2)) := by
  have sub : Disjoint (rg p (2*(m*n))) (rg d (2*count m n (entryBits A))) :=
    Disjoint.mono_left (rg_mono (by omega)) sep
  have matrix : WordsAt s p (fields A) := by
    rw [DenomRAM.after_header, DenomRAM.flat_order, Spec.fractions, List.flatMap_append] at data
    intro i
    have bound : i.val < (fields A ++ Spec.fractions (List.ofFn t)).length := by
      rw [List.length_append]; omega
    have word := wordsAt_get (xs := fields A ++ Spec.fractions (List.ofFn t)) data i.val bound
    rw [List.getElem_append_left i.isLt] at word
    exact word
  apply (runs src dst sub args matrix).result
  intro v fr out
  refine ⟨out, wordsAt_frame data fr ?_⟩
  rw [DenomRAM.after_length]
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have no := Finset.disjoint_left.mp sep hb
  rw [mem_rg] at no hb
  rw [mem_writes] at ha
  omega

/-- Interpretation of a completed table. This is a specification map,
with no division or rational normalization in the physical generator. -/
def pairValue (s : Memory) (d i : ℕ) : ℚ :=
  (s (d+2*i) : ℚ) / (s (d+2*i+1) : ℚ)

theorem Result.decode (h : Result A p d s) :
    (List.range (count m n (entryBits A))).map (pairValue s d) = GridSolve.widths A := by
  change _ = (output A).map GridSolve.decode
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, List.length_map, output_length]
  · intro i hi hj
    have lt : i < (output A).length := by simpa using hj
    have eq := h.at_index lt
    rw [List.getElem_map, List.getElem_range, List.getElem_map, GridSolve.decode_eq, pairValue,
      eq.1, eq.2]
    simp

theorem Result.positive (h : Result A p d s) {i : ℕ} (hi : i < (output A).length) :
    0 < s (d+2*i) ∧ 0 < s (d+2*i+1) := by
  have le := Nat.le_of_lt_succ (hi.trans_eq (output_length A))
  have val := h.pair le
  have mem : Grid.matrixWidth A i ∈ Grid.matrixGrid A := Grid.mem_grid.mpr ⟨i,le,rfl⟩
  obtain ⟨a,b,_⟩ := Grid.matrixGrid_valid A mem
  rw [val.1, val.2]
  exact ⟨Int.natCast_pos.mpr (Nat.mul_pos a a), Int.natCast_pos.mpr (Nat.mul_pos b b)⟩

#print axioms runs
#print axioms placed_run
#print axioms public_run
#print axioms Result.decode

end CVPRelease.GridRAM
