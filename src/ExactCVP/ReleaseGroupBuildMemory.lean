import ExactCVP.ReleaseGroupBuildPlaced

/-! # Memory-only entry and untagged physical tables -/

namespace CVPRelease.GroupBuild

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (TableAt RowAt Fits FitsTable ExactRun)
open Split (IntTable)
open LabelMaterial (Pairs)
open GroupSlice (packed records)
open TileRows (chosen)

open Edge (tableView rowView RegionFits)
open LabelMaterial (InRange readIds)

variable {x : Sources} {u r v m n w : ℕ} {s z : Memory}
  {C : Twice.Cleared m n} {A : IntTable u n} {Y : IntTable v n}
  {h : Fin n → ℤ} {p : Pairs r u}

variable {t : State} {P : Program}

/-- Maximum bit length of the signed entries of a single region. This is
a price parameter in the proof and contributes no input port or RAM scan. -/
def regionWidth (s : Memory) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => max (regionWidth s a k) (GroupSlice.magnitudeBits (s (a+k)).natAbs)

theorem region_fits (s : Memory) (a k : ℕ) : RegionFits s a k (regionWidth s a k) := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    rw [regionWidth, GroupSlice.magnitudeBits_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | rfl
    · exact le_max_of_le_left (ih j lt)
    · exact le_max_right _ _

def signedWidth (s : Memory) (x : Sources) (u v m n : ℕ) :=
  max (max (regionWidth s x.matrix (m*n)) (regionWidth s x.shift n))
    (max (max (regionWidth s x.first m) (regionWidth s x.second m))
         (max (regionWidth s x.rows (u*n)) (regionWidth s x.other (v*n))))

/-- Canonical row-major cleared rectangle and the two actual target vectors. -/
def cleared (s : Memory) (x : Sources) (m n : ℕ) : Twice.Cleared m n :=
  ⟨tableView s x.matrix m n, rowView s x.first m, rowView s x.second m⟩

theorem read_entry (d : Ports x u r v m n s) (valid : InRange s x.ids r u) :
    Entry x (cleared s x m n) (tableView s x.rows u n) (tableView s x.other v n)
      (rowView s x.shift n) (readIds s x.ids r u valid) s :=
  ⟨d, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => rfl, LabelMaterial.readIds_at valid⟩

theorem read_bounds (s : Memory) (x : Sources) (u v m n : ℕ) :
    Bounds (signedWidth s x u v m n) (cleared s x m n) (tableView s x.rows u n)
      (tableView s x.other v n) (rowView s x.shift n) := by
  have fit (a k : ℕ) (le : regionWidth s a k ≤ signedWidth s x u v m n) :
      RegionFits s a k (signedWidth s x u v m n) :=
    fun i hi => (region_fits s a k i hi).trans le
  refine ⟨⟨(fit x.rows (u*n) ?_).rows, fun i => fit x.shift n ?_ i i.isLt,
    (fit x.matrix (m*n) ?_).rows, fun i => fit x.first m ?_ i i.isLt⟩,
    (fit x.other (v*n) ?_).rows, fun i => fit x.second m ?_ i i.isLt⟩ <;>
    unfold signedWidth <;> omega

/-- Read every signed datum and both ID fields from the entry memory.
No bit-width, key, group count, raw list, scratch or output value is an
assumption of this theorem. -/
theorem from_memory (b : Space x u r v m n) (d : Ports x u r v m n t.mem)
    (valid : InRange t.mem x.ids r u) (live : t.halted = false)
    (code : At P t.pc (program t.pc)) :
    ∃ y k, Execution P t y k (signedWidth t.mem x u v m n) x (cleared t.mem x m n)
      (tableView t.mem x.rows u n) (tableView t.mem x.other v n) (rowView t.mem x.shift n)
      (readIds t.mem x.ids r u valid) :=
  build_placed b (read_entry d valid) (read_bounds ..) live code

/-- The unchanged originals as contiguous integer words. The ID stream
has two consecutive words per occurrence in the same order as on entry. -/
structure Packed (x : Sources) (C : Twice.Cleared m n) (A : IntTable u n) (Y : IntTable v n)
    (h : Fin n → ℤ) (p : Pairs r u) (s : Memory) : Prop where
  ports : Ports x u r v m n s
  matrix : WordsAt s x.matrix (zm (Matrix.of C.matrix))
  first : WordsAt s x.first (List.ofFn C.first)
  second : WordsAt s x.second (List.ofFn C.second)
  rows : WordsAt s x.rows (zm (Matrix.of A))
  other : WordsAt s x.other (zm (Matrix.of Y))
  shift : WordsAt s x.shift (List.ofFn h)
  ids : WordsAt s x.ids (zm (Matrix.of (LabelMaterial.idTable p)))

theorem packed_iff : Packed x C A Y h p s ↔ Entry x C A Y h p s := by
  have ids := LabelMaterial.ids_iff_words (s := s) (b := (plan x r v m n).left) (ids := p)
  constructor
  · intro d
    exact ⟨d.ports, Edge.tableAt_iff_words.mpr d.matrix, Edge.rowAt_iff_words.mpr d.first,
      Edge.rowAt_iff_words.mpr d.second, Edge.tableAt_iff_words.mpr d.rows,
      Edge.tableAt_iff_words.mpr d.other, Edge.rowAt_iff_words.mpr d.shift, ids.mpr d.ids⟩
  · intro d
    exact ⟨d.ports, Edge.tableAt_iff_words.mp d.matrix, Edge.rowAt_iff_words.mp d.first,
      Edge.rowAt_iff_words.mp d.second, Edge.tableAt_iff_words.mp d.rows,
      Edge.tableAt_iff_words.mp d.other, Edge.rowAt_iff_words.mp d.shift, ids.mp d.ids⟩

/-- Contiguous words of the five material tables and the other images,
together with the chronological descriptors and sorted raw IDs. -/
theorem Result.flat (d : Result x C A Y h p s z) :
    let l := plan x r v m n
    Packed x C A Y h p z ∧
    WordsAt z l.left.plus (zm (Matrix.of (LabelMaterial.sums A h p))) ∧
    WordsAt z l.left.minus (zm (Matrix.of (LabelMaterial.diffs A p))) ∧
    WordsAt z l.left.label (List.ofFn (LabelMaterial.keys A p)) ∧
    WordsAt z l.left.mid (zm (Matrix.of (LabelMaterial.mids C A h p))) ∧
    WordsAt z l.left.delta (zm (Matrix.of (LabelMaterial.deltas C A p))) ∧
    WordsAt z l.right.out (zm (Matrix.of (OtherRows.values C Y h))) ∧
    z 22 = (groups A p : ℤ) ∧
    WordsAt z l.sorted (Radix.encode (Radix.passes (packed A p) (List.finRange r) n)) ∧
    WordsAt z l.desc (GroupOrder.encodePairs (GroupOrder.descriptors (packed A p))) :=
  ⟨packed_iff.mpr d.input, Edge.tableAt_iff_words.mp d.material.material.plus,
    Edge.tableAt_iff_words.mp d.material.material.minus,
    Edge.rowAt_iff_words.mp d.material.material.label, Edge.tableAt_iff_words.mp d.material.mid,
    Edge.tableAt_iff_words.mp d.material.delta, d.other.words.2, d.words⟩

#print axioms regionWidth
#print axioms signedWidth
#print axioms cleared
#print axioms read_bounds
#print axioms from_memory
#print axioms packed_iff
#print axioms Result.flat

end CVPRelease.GroupBuild
