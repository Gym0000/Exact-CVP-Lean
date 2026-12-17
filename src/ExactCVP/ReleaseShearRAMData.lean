import ExactCVP.ReleaseShearRAMText

/-! # Storage contracts and signed word bounds -/

namespace CVPRelease.ShearRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

/-- Row-major matrix, one contiguous row, one target word and one output row. -/
structure Pointers where
  line : ℕ
  target : ℕ
  matrix : ℕ
  dst : ℕ

structure Row (n : ℕ) where
  i : Fin n
  L : Fin n → ℤ
  b : ℤ
  T : ZM n n

variable {n w : ℕ} {W : Window} {p : Pointers} {x : Row n} {m u : Memory}

def Row.divisor (x : Row n) : ℤ := x.L x.i * x.T x.i x.i
def Row.dot (x : Row n) (j : Fin n) := GramCore.dot x.L (fun l => x.T l j)
def Row.offset (x : Row n) : ℚ := LevelReuse.div x.b x.divisor
def Row.coeff (x : Row n) (j : Fin n) : ℚ :=
  if x.i.val < j.val then LevelReuse.div (x.dot j) x.divisor else RationalChart.Exact.zero

def Row.words (x : Row n) := CenterRAM.rowWords x.offset x.coeff

theorem Row.length (x : Row n) : x.words.length = rowLen n :=
  CenterRAM.rowWords_length ..

/-- No bounds on the incoming output words, scratch, or unrelated memory. -/
structure Fits (x : Row n) (w : ℕ) : Prop where
  line : ∀ l, bits (x.L l) ≤ w
  target : bits x.b ≤ w
  matrix : ∀ l j, bits (x.T l j) ≤ w
  pos : 0 < x.divisor

/-- A read-only segment may be on either side of the output. -/
structure Source (W : Window) (a len dst size : ℕ) : Prop where
  high : 257 < a
  top : a + len ≤ W.hi
  sep : apart a len dst size

structure Layout (W : Window) (n : ℕ) (p : Pointers) : Prop where
  line : Source W p.line n p.dst (rowLen n)
  target : Source W p.target 1 p.dst (rowLen n)
  matrix : Source W p.matrix (n*n) p.dst (rowLen n)
  dst : 257 < p.dst
  top : p.dst + rowLen n ≤ W.hi

structure Bounds (W : Window) (p : Pointers) (x : Row n) (w : ℕ) : Prop where
  layout : Layout W n p
  fits : Fits x w
  wide : width n w ≤ W.width

/-- The read-only region, using the standard integer vector and matrix encodings. -/
structure Data (p : Pointers) (x : Row n) (m : Memory) : Prop where
  count : m 210 = (n : ℤ)
  base : m 214 = (p.matrix : ℤ)
  line : WordsAt m p.line (vw x.L)
  target : m p.target = x.b
  matrix : WordsAt m p.matrix (zm x.T)

structure Input (p : Pointers) (x : Row n) (m : Memory) : Prop extends Data p x m where
  index : m 211 = (x.i.val : ℤ)
  linePtr : m 212 = (p.line : ℤ)
  targetPtr : m 213 = (p.target : ℤ)
  dest : m 215 = (p.dst : ℤ)

structure Active (p : Pointers) (x : Row n) (m : Memory) : Prop extends Data p x m where
  index : m 71 = (x.i.val : ℤ)
  linePtr : m 72 = (p.line : ℤ)
  targetPtr : m 73 = (p.target : ℤ)
  dest : m 75 = (p.dst : ℤ)

/-- A fixed-stride decomposition, also used for the descending table. -/
theorem words_append {a : ℕ} {xs ys : List ℤ} :
    WordsAt m a (xs ++ ys) ↔ WordsAt m a xs ∧ WordsAt m (a + xs.length) ys := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, wordsAt_cons, wordsAt_cons, ih, List.length_cons,
      show a+1+xs.length = a+(xs.length+1) by omega, and_assoc]

theorem words_rows {k stride a : ℕ} (f : Fin k → List ℤ)
    (len : ∀ i, (f i).length = stride) :
    WordsAt m a (List.ofFn f).flatten ↔ ∀ i, WordsAt m (a+i.val*stride) (f i) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons, words_append, len,
      ih (fun j => f j.succ) (fun j => len j.succ)]
    have addr (j : Fin k) : a+j.succ.val*stride = a+stride+j.val*stride := by
      rw [Fin.val_succ, Nat.succ_mul]
      omega
    constructor
    · rintro ⟨head,tail⟩
      refine Fin.cases ?_ (fun j => ?_)
      · simpa using head
      · rw [addr]
        exact tail j
    · intro h
      exact ⟨by simpa using h 0, fun j => by simpa only [addr] using h j.succ⟩

theorem matrix_length {k : ℕ} (T : ZM k n) : (zm T).length = k*n := by
  simp [zm, List.length_flatten, List.map_ofFn, Function.comp_def]

theorem matrix_rows {k a : ℕ} {T : ZM k n} (h : WordsAt m a (zm T)) (l : Fin k) :
    WordsAt m (a + l.val*n) (vw (T l)) :=
  (words_rows (fun i => vw (T i)) (stride := n) (by simp [vw])).mp h l

theorem Data.read (d : Data p x m) (l j : Fin n) :
    m (p.matrix + (l.val*n+j.val)) = x.T l j := by
  rw [← Nat.add_assoc]
  exact CenterRAM.coord_fields.mp (matrix_rows d.matrix l) j

theorem index_lt (l j : Fin n) : l.val*n+j.val < n*n := by
  calc
    _ < l.val*n+n := Nat.add_lt_add_left j.isLt _
    _ = (l.val+1)*n := (Nat.succ_mul ..).symm
    _ ≤ n*n := Nat.mul_le_mul_right n l.isLt

theorem Source.frame {a len dst size h : ℕ} (s : Source W a len dst size)
    (lim : h ≤ 100) (fr : SameOutside (footprint h dst size) m u)
    {xs : List ℤ} (len_eq : xs.length = len) (data : WordsAt m a xs) : WordsAt u a xs := by
  apply wordsAt_frame data fr
  rw [len_eq]
  apply Finset.disjoint_union_left.mpr
  refine ⟨?_, (apart_disjoint s.sep).symm⟩
  apply Finset.disjoint_left.mpr
  intro i hit range
  rw [mem_bankSet] at hit
  rw [mem_rg] at range
  have := s.high
  omega

theorem Source.single {a dst size h : ℕ} (s : Source W a 1 dst size)
    (lim : h ≤ 100) (fr : SameOutside (footprint h dst size) m u) : u a = m a := by
  apply fr
  rw [mem_footprint]
  have := s.high
  have hs := s.sep
  unfold apart at hs
  omega

theorem Data.frame {h : ℕ} (d : Data p x m) (b : Layout W n p)
    (lim : h ≤ 100) (fr : SameOutside (footprint h p.dst (rowLen n)) m u) : Data p x u := by
  have := b.dst
  refine ⟨(fr _ (by rw [mem_footprint]; omega)).trans d.count,
    (fr _ (by rw [mem_footprint]; omega)).trans d.base,
    b.line.frame lim fr (List.length_ofFn) d.line, (b.target.single lim fr).trans d.target,
    b.matrix.frame lim fr (matrix_length _) d.matrix⟩

theorem Input.frame (d : Input p x m) (b : Layout W n p)
    (fr : SameOutside (writes p.dst n) m u) : Input p x u := by
  have := b.dst
  exact ⟨d.toData.frame b (by decide : 76 ≤ 100) fr,
    (fr _ (by rw [writes, mem_footprint]; omega)).trans d.index,
    (fr _ (by rw [writes, mem_footprint]; omega)).trans d.linePtr,
    (fr _ (by rw [writes, mem_footprint]; omega)).trans d.targetPtr,
    (fr _ (by rw [writes, mem_footprint]; omega)).trans d.dest⟩

theorem Active.frame (d : Active p x m) (b : Layout W n p)
    (fr : SameOutside (footprint 70 p.dst (rowLen n)) m u) : Active p x u := by
  have := b.dst
  exact ⟨d.toData.frame b (by decide : 70 ≤ 100) fr,
    (fr _ (by rw [mem_footprint]; omega)).trans d.index,
    (fr _ (by rw [mem_footprint]; omega)).trans d.linePtr,
    (fr _ (by rw [mem_footprint]; omega)).trans d.targetPtr,
    (fr _ (by rw [mem_footprint]; omega)).trans d.dest⟩

theorem Active.keep {a : ℕ} (d : Active p x m) (b : Layout W n p) (lim : a ≤ 70)
    (fr : SameOutside (bankSet a) m u) : Active p x u :=
  d.frame b (fr.mono (bank_sub lim))

theorem Layout.room (b : Layout W n p) : 256 < W.hi := by
  have := b.dst
  have := b.top
  omega

theorem Layout.len (b : Layout W n p) : n ≤ W.hi := by have := b.line.top; omega

theorem Bounds.word (b : Bounds W p x w) : width n w ≤ (W.env 0).width := by
  have := b.wide
  simp only [Window.env]
  omega

theorem Fits.mul (b : Fits x w) (l j : Fin n) :
    bits (x.L l * x.T l j) ≤ w+w :=
  (LinftySVP.Algorithm.bits_mul_bound ..).trans (Nat.add_le_add (b.line l) (b.matrix l j))

theorem Fits.den (b : Fits x w) : bits x.divisor ≤ width n w :=
  (b.mul x.i x.i).trans (by unfold width; omega)

def sumAt (x : Row n) (j : Fin n) (a : ℕ) : ℤ :=
  ∑ l ∈ CenterRAM.doneSet n a, x.L l * x.T l j

theorem sum_end (x : Row n) (j : Fin n) : sumAt x j 0 = x.dot j := by
  rw [sumAt, CenterRAM.doneSet_zero, Row.dot, GramCore.dot_eq]

theorem sum_step (x : Row n) (l j : Fin n) :
    sumAt x j l.val = x.L l * x.T l j + sumAt x j (l.val+1) := by
  rw [sumAt, CenterRAM.doneSet_step, Finset.sum_insert (CenterRAM.fresh l), sumAt]

theorem Fits.sum (b : Fits x w) (j : Fin n) (a : ℕ) : bits (sumAt x j a) ≤ width n w := by
  have le := (Finset.card_le_univ (CenterRAM.doneSet n a)).trans_eq (Fintype.card_fin n)
  exact (CenterBits.sum_size (g := fun l => x.L l * x.T l j)
    (fun l => b.mul l j) (CenterRAM.doneSet n a)).trans (by unfold width; omega)

theorem Fits.dot (b : Fits x w) (j : Fin n) : bits (x.dot j) ≤ width n w :=
  sum_end x j ▸ b.sum j 0

theorem Bounds.small (b : Bounds W p x w) : w ≤ (W.env 0).width :=
  le_trans (by unfold width; omega) b.word

#print axioms Row.words
#print axioms Data.read
#print axioms Fits.dot
end CVPRelease.ShearRAM
