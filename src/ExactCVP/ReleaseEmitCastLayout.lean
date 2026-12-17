import ExactCVP.ReleaseEmitCastTape
import ExactCVP.ReleaseEmitCastBatch

/-!
# Offsets in the projected forest layout

A signed row has one word per coordinate. Both the child and the
concatenation retain an independent count even at width zero. The
matrix sampler has an empty bit block, while the matrix producer still
allocates a square integer array and its diagonal.
-/

namespace CVPRelease.EmitCast

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open SpineLaw (Rows reindex depth confidence)
open ForestArgs (rowWords emitArgs)
open Front (arrivals cap)

variable {k p l n i f u : ℕ} {m old : Memory}

/-- The same words can be indexed at either rank, including the
physical address of every signed coordinate. -/
theorem coordinate (e : k = l) {xs : Rows l} (h : WordsAt m f (rowWords xs))
    (r : ℕ) (hr : r < xs.length) (j : Fin k) :
    WordsAt m f (rowWords (reindex e xs)) ∧
    f + r*k + j.val = f + r*l + (Fin.cast e j).val ∧
    m (f + r*k + j.val) = xs[r] (Fin.cast e j) := by
  subst k
  rw [SpineLaw.reindex_self]
  exact ⟨h, rfl, ForestArgs.rowWords_get h r hr j⟩

theorem cursor {xs : Rows (15*0+l)}
    (h : ForestArgs.Concat (emitArgs n l i f) old (lowerRows xs) u m) :
    m 117 = xs.length ∧ m 118 = f ∧ m 119 = u ∧ WordsAt m f (rowWords xs) ∧
      (m 118).toNat + (m 117).toNat*l = f + xs.length*l ∧
      f + xs.length*l + u*cap l 0 (Regime.pad n)*l ≤ (emitArgs n l i f).frontier := by
  have eq : (rowWords (lowerRows xs)).length = xs.length*l := by
    rw [ForestArgs.rowWords_length, lower_count]
  have room := h.fits
  have cur := h.cursor
  erw [eq] at room cur
  exact ⟨h.used.trans (congrArg Nat.cast (lower_count xs)), h.base, h.remaining,
    by rw [← lower_words]; exact h.rows, cur, room⟩

/-- Given the writer's new words and counts, the very same physical
concatenation satisfies the existing invariant at the projected rank. -/
theorem append {xs ys : Rows (15*0+l)} {z : Memory}
    (h : ForestArgs.Concat (emitArgs n l i f) old (lowerRows xs) (u+1) m)
    (hi : 256 < f) (bound : ys.length ≤ cap l 0 (Regime.pad n))
    (keep : ∀ j, 256 < j → j < f + xs.length*l → z j = m j)
    (data : WordsAt z (f + xs.length*l) (rowWords ys))
    (used : z 117 = ((xs.length + ys.length : ℕ) : ℤ)) (base : z 118 = f)
    (pending : z 119 = u) :
    ForestArgs.Concat (emitArgs n l i f) old (lowerRows (xs ++ ys)) u z := by
  have eq : (rowWords (lowerRows xs)).length = xs.length*l := by
    rw [ForestArgs.rowWords_length, lower_count]
  erw [show lowerRows (xs ++ ys) = lowerRows xs ++ lowerRows ys from List.map_append]
  refine h.append hi ?_ ?_ ?_ ?_ base pending
  · erw [lower_count]; exact bound
  · erw [eq]; exact keep
  · erw [eq, lower_words]; exact data
  · erw [lower_count, lower_count]; exact used

/-- What the next tree reads from a returned initializer. -/
theorem registers (h : ForestArgs.Live (emitArgs n l i f) m) :
    let w := Regime.pad n
    let R := Cover.repetitions l w (6+Regime.logarithm n)
    let j := 24*Regime.logarithm n*i-1
    let C := cap l 0 w
    m 100 = 0 ∧ m 101 = l ∧ m 102 = j ∧ m 103 = arrivals l 0 w ∧ m 25 = w ∧
    m 116 = C ∧ m 117 = 0 ∧ m 118 = f ∧ m 119 = R ∧ m 113 = ((f+R*C*l : ℕ) : ℤ) ∧
    ForestArgs.matrixSize m = 0 ∧ ForestArgs.currentRank m = l ∧
    (∀ sums table rows qs,
      TreeHead.Header (TreeHead.fromForest (emitArgs n l i f) sums table rows qs) 0 l m) := by
  intro w R j C
  have dims : m 100 = 0 := h.split
  have cols : m 101 = l := h.suffix
  refine ⟨dims, cols, h.inner, h.records, h.pad, h.limit, h.used, h.base, h.remaining,
    h.free, ?_, ?_, TreeHead.forest_header h.toHeader⟩
  · simp [ForestArgs.matrixSize, dims]
  · simp [ForestArgs.currentRank, dims, cols]

/-- The materialized square and diagonal still take space. The empty
binary rectangle takes no words at either end. -/
theorem offsets (sums table rows qs : ℕ) :
    let x := emitArgs n l i f
    let a := TreeHead.fromForest x sums table rows qs
    let d := a.draw 0 l
    d.area = 0 ∧ d.n = l ∧ d.square = x.frontier ∧
      d.diag = x.frontier+l*l ∧ d.raw = x.frontier+l*l+l ∧ d.next = x.frontier+l*l+l := by
  intro x a d
  have area : d.area = 0 := Nat.zero_mul l
  have dim : d.n = l := rank l
  have first : d.square = x.frontier := by rw [MatrixDraw.Params.square, area]; rfl
  have diag : d.diag = x.frontier+l*l := by
    change d.square+d.n*d.n = _
    rw [first, dim]
  have raw : d.raw = x.frontier+l*l+l := by rw [MatrixDraw.Params.raw, diag, dim]
  exact ⟨area, dim, first, diag, raw, by rw [MatrixDraw.Params.next, raw, area, Nat.add_zero]⟩

variable (B : Spec.Basis p l) (y : Fin p → ℚ) (v : ℚ)
    (child : Rows (l-(Projector.step B v n).cut.val))

/-- A single register interpretation for the physical and projected
bits, and the exact mark and path payloads per record. -/
theorem bits (h : ForestArgs.Header (emitArgs n l (Projector.step B v n).index f) m) :
    let r := prepared B y v n child
    let j := depth n (Projector.step B v n).index
    let w := Regime.pad n
    let R := Cover.repetitions l w (confidence n)
    ForestArgs.recordSize m r.count = r.count + (j+1)*(2*(j+1)+1) ∧
    ForestArgs.tapeSize m r.count = Front.totalBits 0 l (15*0+l) j w r.count R ∧
    ForestArgs.tapeSize m r.count = TableRows.tapeBits l j w (mark B y v n child).bits R ∧
    ForestArgs.tapeSize m r.count = R * (2^(l+4*w) * (r.count + (j+1)*(2*(j+1)+1))) := by
  intro r j w R
  have eq : ForestArgs.tapeSize m r.count = TableRows.tapeBits l j w r.count R :=
    ForestArgs.emit_tape h _
  have same : ForestArgs.tapeSize m r.count =
      TableRows.tapeBits l j w (mark B y v n child).bits R := by rw [count]; exact eq
  exact ⟨by rw [ForestArgs.recordSize, h.inner, Int.toNat_natCast]; rfl,
    same.trans (tape_length B y v n child j w R), same, eq.trans (TableRows.tapeBits_eq ..)⟩

theorem request_valid (pos : 0 < child.length) (full : LinearIndependent ℚ B.col)
    (hv : 0 < v) (hn : 0 < n) (sums table rows qs : ℕ) :
    let x := emitArgs n l (Projector.step B v n).index f
    TreeHead.Valid (TreeHead.fromForest x sums table rows qs) (request B y v n child pos) := by
  have lift {k : ℕ} (e : k = l) :
      LinearIndependent ℚ (fun j : Fin k => B.col (Fin.cast e j)) := by
    subst k
    exact full
  exact ⟨(request_fields B y v n child pos).2.2.2.1, lift (rank l), hv, hn⟩

#print axioms coordinate
#print axioms cursor
#print axioms append
#print axioms registers
#print axioms offsets
#print axioms bits
#print axioms request_valid

end CVPRelease.EmitCast
