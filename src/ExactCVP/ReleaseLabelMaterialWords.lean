import ExactCVP.ReleaseLabelMaterialCost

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

/-- The resident payload is an ordinary row-major r by 2 matrix. -/
def idTable (ids : Pairs r u) : IntTable r 2 :=
  fun i j => if j.val = 0 then ((ids i).1.val : ℤ) else ((ids i).2.val : ℤ)

theorem ids_iff_words : IdsAt s b.ids ids ↔ WordsAt s b.ids (zm (Matrix.of (idTable ids))) := by
  rw [← Edge.tableAt_iff_words]
  constructor
  · intro v i j
    fin_cases j
    · exact (v i).1
    · exact (v i).2
  · intro v i
    exact ⟨v i 0, v i 1⟩

structure Args (b : Bases) (r m n : ℕ) (s : Memory) : Prop extends GatherArgs b r n s where
  num : s 210 = (m : ℤ)
  base : s 212 = (b.matrix : ℤ)
  target : s 228 = (b.target : ℤ)
  mid : s 229 = (b.mid : ℤ)
  delta : s 230 = (b.delta : ℤ)

structure Packed (b : Bases) (C : Twice.Cleared m n) (A : IntTable u n) (h : Fin n → ℤ)
    (ids : Pairs r u) (s : Memory) : Prop where
  args : Args b r m n s
  rows : WordsAt s b.rows (zm (Matrix.of A))
  shift : WordsAt s b.shift (List.ofFn h)
  pairs : WordsAt s b.ids (zm (Matrix.of (idTable ids)))
  matrix : WordsAt s b.matrix (zm (Matrix.of C.matrix))
  target : WordsAt s b.target (List.ofFn C.first)

theorem packed_iff : Packed b C A h ids s ↔ Entry b C A h ids s := by
  constructor
  · intro d
    exact ⟨⟨d.args.toGatherArgs, Edge.tableAt_iff_words.mpr d.rows,
      Edge.rowAt_iff_words.mpr d.shift, ids_iff_words.mpr d.pairs⟩,
      d.args.num, d.args.base, d.args.target, d.args.mid, d.args.delta,
      Edge.tableAt_iff_words.mpr d.matrix, Edge.rowAt_iff_words.mpr d.target⟩
  · intro d
    exact ⟨⟨d.input.args, d.original.num, d.original.base, d.original.target, d.original.mid,
      d.original.delta⟩, Edge.tableAt_iff_words.mp d.input.rows, Edge.rowAt_iff_words.mp d.input.shift,
      ids_iff_words.mp d.input.pairs, Edge.tableAt_iff_words.mp d.original.data,
      Edge.rowAt_iff_words.mp d.original.first⟩

theorem words_run (l : Layout W b u r m n) (d : Packed b C A h ids s)
    (a : Bounds w C A h) (wide : width u n w ≤ W.width) :
    Runs W materialText s (ticks r m n) (writes b r m n) (fun z =>
      Packed b C A h ids z ∧
      WordsAt z b.plus (zm (Matrix.of (sums A h ids))) ∧
      WordsAt z b.minus (zm (Matrix.of (diffs A ids))) ∧
      WordsAt z b.label (List.ofFn (keys A ids)) ∧
      WordsAt z b.mid (zm (Matrix.of (mids C A h ids))) ∧
      WordsAt z b.delta (zm (Matrix.of (deltas C A ids)))) := by
  obtain ⟨_, path, res⟩ := material_exact l (packed_iff.mp d) a wide
  exact path.runs ⟨packed_iff.mpr ⟨res.material.input, res.original⟩,
    Edge.tableAt_iff_words.mp res.material.plus, Edge.tableAt_iff_words.mp res.material.minus,
    Edge.rowAt_iff_words.mp res.material.label, Edge.tableAt_iff_words.mp res.mid,
    Edge.tableAt_iff_words.mp res.delta⟩

/-- The key equality test is stated directly on the two resident words. -/
theorem Result.equal_keys (d : Result b C A h ids z) (i j : Fin r) :
    z (b.label+i.val) = z (b.label+j.val) ↔
      Twice.label (A (ids i).1) (A (ids i).2) = Twice.label (A (ids j).1) (A (ids j).2) := by
  rw [d.material.label i, d.material.label j, keys_iff]

theorem Result.exact_halves (d : Result b C A h ids z) (i j : Fin r) :
    z (b.label+i.val) = z (b.label+j.val) ↔ ∀ k,
      2 * Twice.half (A (ids i).1) (A (ids i).2) (A (ids j).1) (A (ids j).2) k =
        A (ids i).1 k + A (ids i).2 k + A (ids j).1 k - A (ids j).2 k :=
  (d.equal_keys i j).trans Twice.label_iff_exact

/-- All five output regions and the two payload IDs for one occurrence.
These equations refer to actual memory, with no decoding of a permutation. -/
theorem Result.at_index (d : Result b C A h ids z) (i : Fin r) :
    let a := A (ids i).1
    let c := A (ids i).2
    z (b.ids+i.val*2) = ((ids i).1.val : ℤ) ∧ z (b.ids+i.val*2+1) = ((ids i).2.val : ℤ) ∧
    (∀ j : Fin n, z (b.plus+i.val*n+j.val) = a j+c j+h j ∧
      z (b.minus+i.val*n+j.val) = a j-c j) ∧
    z (b.label+i.val) = pack (fun j => a j-c j) 0 ∧
    (∀ j : Fin m, z (b.mid+i.val*m+j.val) = C.W' h a c j ∧
      z (b.delta+i.val*m+j.val) = C.Z' a c j) :=
  ⟨(d.material.input.pairs i).1, (d.material.input.pairs i).2,
    fun j => ⟨d.material.plus i j, d.material.minus i j⟩, d.material.label i,
    fun j => ⟨d.mid i j, d.delta i j⟩⟩

#print axioms words_run
#print axioms Result.at_index
#print axioms Result.equal_keys
#print axioms Result.exact_halves

end CVPRelease.LabelMaterial
