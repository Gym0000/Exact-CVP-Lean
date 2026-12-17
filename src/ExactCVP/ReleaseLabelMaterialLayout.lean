import ExactCVP.ReleaseLabelMaterialAddress

namespace CVPRelease.LabelMaterial

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)

/-- Independently chosen absolute addresses, with one word per signed entry. -/
structure Bases where
  rows : ℕ
  shift : ℕ
  ids : ℕ
  plus : ℕ
  minus : ℕ
  label : ℕ
  matrix : ℕ
  target : ℕ
  mid : ℕ
  delta : ℕ

variable {W : Window} {s z : Memory} {u r m n w : ℕ} {b : Bases}
  {A : IntTable u n} {h : Fin n → ℤ} {ids : Pairs r u}

def vectors (b : Bases) (r n : ℕ) := both b.plus b.minus (r*n)
def gathered (b : Bases) (r n : ℕ) := vectors b r n ∪ rg b.label r
def slice (b : Bases) (n : ℕ) (i : Fin r) :=
  insert (b.label+i.val) (both (b.plus+i.val*n) (b.minus+i.val*n) n)

def pointers := rg 234 4
def gatherTemps := pointers ∪ inner
def gatherWrites (b : Bases) (r n : ℕ) := scanWrites gatherTemps (gathered b r n)

structure GatherLayout (W : Window) (b : Bases) (u r n : ℕ) : Prop where
  rows : Buffer W b.rows (u*n)
  shift : Buffer W b.shift n
  pairs : Buffer W b.ids (r*2)
  dest : Duo W b.plus b.minus (r*n)
  label : Buffer W b.label r
  distinct : Disjoint (vectors b r n) (rg b.label r)
  rowsFree : Disjoint (rg b.rows (u*n)) (gathered b r n)
  shiftFree : Disjoint (rg b.shift n) (gathered b r n)
  pairsFree : Disjoint (rg b.ids (r*2)) (gathered b r n)

structure GatherArgs (b : Bases) (r n : ℕ) (s : Memory) : Prop where
  cols : s 211 = (n : ℤ)
  count : s 221 = (r : ℤ)
  rows : s 222 = (b.rows : ℤ)
  shift : s 223 = (b.shift : ℤ)
  pairs : s 224 = (b.ids : ℤ)
  plus : s 225 = (b.plus : ℤ)
  minus : s 226 = (b.minus : ℤ)
  label : s 227 = (b.label : ℤ)

structure Input (b : Bases) (A : IntTable u n) (h : Fin n → ℤ) (ids : Pairs r u)
    (s : Memory) : Prop where
  args : GatherArgs b r n s
  rows : TableAt s b.rows A
  shift : RowAt s b.shift h
  pairs : IdsAt s b.ids ids

structure Material (b : Bases) (A : IntTable u n) (h : Fin n → ℤ) (ids : Pairs r u)
    (s : Memory) : Prop where
  input : Input b A h ids s
  plus : TableAt s b.plus (sums A h ids)
  minus : TableAt s b.minus (diffs A ids)
  label : RowAt s b.label (keys A ids)

theorem scan_disjoint {p d : ℕ} {F out : Finset ℕ} (buf : Buffer W p d)
    (low : ∀ a ∈ F, a ≤ 256) (free : Disjoint (rg p d) out) :
    Disjoint (rg p d) (scanWrites F out) := by
  refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_left.mpr ?_, free⟩
  intro i hi he
  have := buf.above hi
  rcases Finset.mem_union.mp he with ho | hf
  · simp only [outer, Finset.mem_insert, Finset.mem_singleton] at ho
    omega
  · exact Nat.not_lt_of_ge (low i hf) this

theorem mem_gatherTemps {a : ℕ} :
    a ∈ gatherTemps ↔ (234 ≤ a ∧ a < 247) ∨ a = 256 := by
  simp only [gatherTemps, pointers, Finset.mem_union, mem_inner, mem_rg]
  omega

theorem gather_low (a : ℕ) (ha : a ∈ gatherTemps) : a ≤ 256 := by
  rw [mem_gatherTemps] at ha
  omega

theorem GatherLayout.high (l : GatherLayout W b u r n) (a : ℕ)
    (ha : a ∈ gathered b r n) : 256 < a :=
  (Finset.mem_union.mp ha).elim l.dest.above l.label.above

theorem GatherLayout.reg (l : GatherLayout W b u r n) (a : ℕ)
    (ha : a < 231) : a ∉ gatherWrites b r n := by
  intro e
  rcases Finset.mem_union.mp e with h1 | h2
  · simp only [Finset.mem_union, outer, Finset.mem_insert, Finset.mem_singleton,
      mem_gatherTemps] at h1
    omega
  · have := l.high a h2
    omega

theorem slice_sub (b : Bases) (n : ℕ) (i : Fin r) : slice b n i ⊆ gathered b r n :=
  Finset.insert_subset (Finset.mem_union_right _ (slot_mem b.label i))
    ((both_sub _ _ _ i).trans Finset.subset_union_left)

theorem GatherLayout.slices (l : GatherLayout W b u r n) (i j : Fin r) (ne : i ≠ j) :
    Disjoint (slice b n i) (slice b n j) := by
  have hi := Finset.disjoint_left.mp l.distinct.symm (slot_mem b.label i)
  have hj := Finset.disjoint_left.mp l.distinct.symm (slot_mem b.label j)
  have neq : i.val ≠ j.val := fun e => ne (Fin.ext e)
  unfold slice
  rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
  refine ⟨?_, fun e => hj (both_sub _ _ _ i e), l.dest.slices ne⟩
  intro e
  rcases Finset.mem_insert.mp e with e | e
  · omega
  · exact hi (both_sub _ _ _ j e)

theorem GatherLayout.select (l : GatherLayout W b u r n) (i : Fin r) (j k : Fin u) :
    RowLayout W (b.rows+j.val*n) (b.rows+k.val*n) b.shift
      (b.plus+i.val*n) (b.minus+i.val*n) n :=
  ⟨l.rows.row j, l.rows.row k, l.shift, l.dest.row i,
    l.rowsFree.mono (row_sub _ _ j) ((both_sub _ _ _ i).trans Finset.subset_union_left),
    l.rowsFree.mono (row_sub _ _ k) ((both_sub _ _ _ i).trans Finset.subset_union_left),
    l.shiftFree.mono_right ((both_sub _ _ _ i).trans Finset.subset_union_left)⟩

theorem Input.transport {F : Finset ℕ} (d : Input b A h ids s) (fr : SameOutside F s z)
    (reg : ∀ a, 210 ≤ a → a ≤ 227 → a ≠ 213 → a ≠ 214 → a ≠ 216 → a ∉ F)
    (xs : Disjoint (rg b.rows (u*n)) F) (hs : Disjoint (rg b.shift n) F)
    (ps : Disjoint (rg b.ids (r*2)) F) : Input b A h ids z := by
  refine ⟨?_, keepTable d.rows xs fr, keepRow d.shift hs fr, d.pairs.keep ps fr⟩
  constructor <;> refine (fr _ (reg _ (by decide) (by decide) (by decide)
    (by decide) (by decide))).trans ?_
  · exact d.args.cols
  · exact d.args.count
  · exact d.args.rows
  · exact d.args.shift
  · exact d.args.pairs
  · exact d.args.plus
  · exact d.args.minus
  · exact d.args.label

theorem Input.keep (d : Input b A h ids s) (l : GatherLayout W b u r n)
    (fr : SameOutside (gatherWrites b r n) s z) : Input b A h ids z :=
  d.transport fr (fun a _ hi _ _ _ => l.reg a (by omega))
    (scan_disjoint l.rows gather_low l.rowsFree)
    (scan_disjoint l.shift gather_low l.shiftFree)
    (scan_disjoint l.pairs gather_low l.pairsFree)

#print axioms Input.keep
#print axioms GatherLayout.slices

end CVPRelease.LabelMaterial
