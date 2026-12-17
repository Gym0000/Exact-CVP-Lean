import ExactCVP.ReleasePackRowsRun

/-!
# Stable representatives of signed rows

The caller supplies the ID stream and result pointer. The stream may contain
repetitions. Its original order determines which ID represents each vector.
The only arrays written are the u keys, u IDs, and the result prefix.
-/

namespace CVPRelease.PackRows

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Split (IntTable)

variable {W : Window} {m v : Memory} {src dst ids out u d w : ℕ} {X : IntTable u d}
variable {xs ys : List (Fin u)}

/-- The second text consumes the registers returned by the first text directly. -/
def packDistinct : Text := .seq packRows Distinct.sortDistinct
def distinctProgram (pc : ℕ) : Program := fragment ctl (lowered packDistinct) pc

theorem packDistinct_clean : coinFree (lowered packDistinct) = true :=
  coinFree_seq packRows_clean Distinct.sortDistinct_clean

theorem packDistinct_size : (lowered packDistinct).size = 156 := rfl

theorem distinctProgram_length (pc : ℕ) : (distinctProgram pc).length = 156 := by
  rw [distinctProgram, fragment_length, packDistinct_size]

def distinctTicks (u d w : ℕ) :=
  packTicks u d w + ((keyBits w d * (65*u+27)+3) + (23*u+9))

def distinctWrites (dst ids out u : ℕ) :=
  packWrites dst u ∪ Distinct.sortDistinctWrites ids out u

theorem mem_distinctWrites {a : ℕ} : a ∈ distinctWrites dst ids out u ↔
    (20 ≤ a ∧ a < 30) ∨ a = 200 ∨ a = 202 ∨ a = 203 ∨ a = 205 ∨ a = 206 ∨ a = 256 ∨
    (dst ≤ a ∧ a < dst+u) ∨ (ids ≤ a ∧ a < ids+u) ∨ (out ≤ a ∧ a < out+u) := by
  rw [distinctWrites, Finset.mem_union, mem_packWrites, Distinct.mem_sortDistinctWrites]
  omega

/-- Physical layout for the two successive calls. Source separation from
the ID and result arrays is needed only to preserve those original source
words after the second call. -/
structure SortLayout (W : Window) (src dst ids out u d : ℕ) : Prop where
  pack : Layout W src dst u d
  idHigh : 256 < ids
  idEnd : ids+u ≤ W.hi
  keyIDs : apart dst u ids u
  output : Distinct.Fresh W dst ids out u

theorem SortLayout.radix (lay : SortLayout W src dst ids out u d)
    (wide : wordWidth w d ≤ (W.env 0).width) :
    Radix.Layout W dst ids u (keyBits w d) (keyBits w d) := by
  unfold wordWidth at wide
  exact ⟨lay.pack.destHigh, lay.idHigh, lay.keyIDs, lay.pack.destEnd, lay.idEnd,
    by omega, by omega⟩

/-- A single sufficient bound for both Horner arithmetic and the two
base-u digits temporarily stored together by the in-place scatter. -/
def sortWidth (u d w : ℕ) := max (wordWidth w d) (u.size + u.size)

theorem sortWidth_fits (wide : sortWidth u d w ≤ (W.env 0).width) :
    wordWidth w d ≤ (W.env 0).width ∧ Radix.PairFits W u := by
  obtain ⟨hw, hu⟩ := max_le_iff.mp wide
  refine ⟨hw, ?_⟩
  unfold Radix.PairFits
  calc
    u*u ≤ 2^u.size * 2^u.size := Nat.mul_le_mul (Nat.lt_size_self u).le (Nat.lt_size_self u).le
    _ = 2^(u.size + u.size) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hu

/-- The first occurrence of every represented row, in terms of whole
vectors and concrete output words. -/
structure FirstRows (X : IntTable u d) (xs ys : List (Fin u)) (out : ℕ) (v : Memory) : Prop where
  unique : (ys.map X).Nodup
  covers : ∀ x, x ∈ ys.map X ↔ x ∈ xs.map X
  count : v 22 = ((xs.map X).toFinset.card : ℤ)
  first : ∀ i ∈ xs, ∃! j : Fin ys.length, X (ys.get j) = X i ∧
    v (out+j.val) = ((ys.get j).val : ℤ) ∧
    ∃ left right, xs = left ++ ys.get j :: right ∧ ∀ k ∈ left, X k ≠ X i

theorem firstRows (hx : Edge.FitsTable w X)
    (h : Distinct.Output m out (keys w X) xs ys v) : FirstRows X xs ys out v := by
  have unique : (ys.map X).Nodup :=
    List.pairwise_map.mpr (h.spec.strict.imp fun {i j} lt eq =>
      lt.ne ((keys_eq_iff hx i j).mpr eq))
  have covers : ∀ x, x ∈ ys.map X ↔ x ∈ xs.map X := by
    intro x
    constructor
    · intro mem
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
      have hit := (h.spec.keys (keys w X i)).mp (List.mem_map.mpr ⟨i, hi, rfl⟩)
      obtain ⟨j, hj, eq⟩ := List.mem_map.mp hit
      exact List.mem_map.mpr ⟨j, hj, (keys_eq_iff hx j i).mp eq⟩
    · intro mem
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
      have hit := (h.spec.keys (keys w X i)).mpr (List.mem_map.mpr ⟨i, hi, rfl⟩)
      obtain ⟨j, hj, eq⟩ := List.mem_map.mp hit
      exact List.mem_map.mpr ⟨j, hj, (keys_eq_iff hx j i).mp eq⟩
  refine ⟨unique, covers, ?_, ?_⟩
  · have eq : (xs.map X).toFinset = (ys.map X).toFinset := by
      ext x
      simp only [List.mem_toFinset, covers]
    rw [h.count, eq, List.toFinset_card_of_nodup unique, List.length_map]
  · intro i hi
    have hit : keys w X i ∈ xs.map (keys w X) := List.mem_map.mpr ⟨i, hi, rfl⟩
    simpa only [ne_eq, keys_eq_iff hx] using h.first_at hit

/-- The complete frame of the composed call. Even when a caller reuses
source storage after packing, all source words outside the two write
buffers survive. -/
structure SortFrame (src dst ids out u d : ℕ) (m v : Memory) : Prop where
  frame : SameOutside (distinctWrites dst ids out u) m v
  source : Disjoint (rg src (u*d)) (rg ids u ∪ rg out u) →
    ∀ a ∈ rg src (u*d), v a = m a
  unused : ∀ a, 256 < a → a ∉ rg dst u → a ∉ rg ids u → a ∉ rg out u → v a = m a
  descriptors : ∀ a, 210 ≤ a → a < 256 → v a = m a
  idPtr : v 201 = m 201
  resultPtr : v 204 = m 204

theorem sort_frame (lay : SortLayout W src dst ids out u d)
    (fr : SameOutside (distinctWrites dst ids out u) m v) :
    SortFrame src dst ids out u d m v := by
  have high := lay.pack.destHigh
  have highI := lay.idHigh
  have highO := lay.output.high
  have unused : ∀ a, 256 < a → a ∉ rg dst u → a ∉ rg ids u → a ∉ rg out u → v a = m a := by
    intro a ha fk fi fo
    rw [mem_rg] at fk fi fo
    exact fr _ (by rw [mem_distinctWrites]; omega)
  refine ⟨fr, ?_, unused, ?_, fr 201 (by rw [mem_distinctWrites]; omega),
    fr 204 (by rw [mem_distinctWrites]; omega)⟩
  · intro free a ha
    have lo := lay.pack.sourceHigh
    have mem := mem_rg.mp ha
    have sep := Finset.disjoint_left.mp free ha
    rw [Finset.mem_union, not_or] at sep
    exact unused a (by omega) (Finset.disjoint_left.mp lay.pack.separate ha) sep.1 sep.2
  · intro a lo hi
    exact fr a (by rw [mem_distinctWrites]; omega)

/-- The unused result tail is compared to memory before packing. -/
structure Sorted (before : Memory) (src dst ids out w : ℕ) (X : IntTable u d)
    (xs : List (Fin u)) (v : Memory) : Prop where
  saved : SortFrame src dst ids out u d before v
  result : Distinct.Result before dst ids out (keyBits w d) (keys w X) xs v
  rows : FirstRows X xs (Distinct.distinctIDs (keys w X) xs (keyBits w d)) out v
  equal : ∀ i j : Fin u, v (dst+i.val) = v (dst+j.val) ↔ X i = X j

/-- Preloading IDs requires no constraint on the contents of the other
buffers. The order need not be a permutation of the row indices. -/
structure Stream (m : Memory) (ids out : ℕ) (xs : List (Fin u)) : Prop where
  idPtr : m 201 = (ids : ℤ)
  resultPtr : m 204 = (out : ℤ)
  length : xs.length = u
  words : WordsAt m ids (Radix.encode xs)

theorem packDistinct_run (lay : SortLayout W src dst ids out u d)
    (input : Input src dst w X m) (hx : Edge.FitsTable w X)
    (wide : wordWidth w d ≤ (W.env 0).width) (pairs : Radix.PairFits W u)
    (stream : Stream m ids out xs) :
    Runs W packDistinct m (distinctTicks u d w) (distinctWrites dst ids out u)
      (Sorted m src dst ids out w X xs) := by
  apply (pack_run lay.pack input hx wide).seq
  intro s fr packed
  have keep : WordsAt s ids (Radix.encode xs) := by
    intro i
    have high := lay.idHigh
    have len : i.val < u := by simpa [Radix.encode, stream.length] using i.isLt
    have sep := lay.keyIDs
    unfold apart at sep
    exact (packed.saved.unused _ (by omega) (by rw [mem_rg]; omega)).trans (stream.words i)
  have sort := Distinct.sortDistinct_run (lay.radix wide) lay.output (keys_lt hx) pairs
    (packed.radixArgs stream.idPtr) packed.keysAt stream.length keep packed.ready.count
    (packed.saved.result.trans stream.resultPtr)
  apply sort.result
  intro z fr' h
  refine ⟨sort_frame lay (fr.union_trans fr'), ?_, firstRows hx h.output, ?_⟩
  · refine ⟨h.sorted, h.dest, h.output.words, h.output.count, h.output.bound, h.output.spec, ?_⟩
    intro j hj hu
    have high := lay.output.high
    have sep := lay.output.keys
    unfold apart at sep
    exact (h.output.untouched j hj hu).trans
      (packed.saved.unused _ (by omega) (by rw [mem_rg]; omega))
  · intro i j
    rw [h.sorted.saved.keys i, h.sorted.saved.keys j, Int.ofNat_inj, keys_eq_iff hx]

#print axioms packDistinct
#print axioms distinctProgram
#print axioms firstRows
#print axioms packDistinct_run

end CVPRelease.PackRows
