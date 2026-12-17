import ExactCVP.ReleaseShearRAMLevel

/-!
# Descending cache traversal

Descriptors 210 through 215 now hold n, k, entries base, targets base,
matrix base and output base. Only the first k input rows and targets
are required. Neither the denominator nor the cache's old pivots are read.
-/

namespace CVPRelease.ShearRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {n k w : ℕ} {W : Window} {p : Pointers} {C : LevelReuse.Cache n}
  {T : ZM n n} {hk : k ≤ n} {m u : Memory}

def batchInit : Ops :=
  [.const r[82] 1, .const r[83] 0, .add r[80] r[211] r[83], .add r[81] r[215] r[83]]

def selectOps : Ops :=
  [.sub r[80] r[80] r[82], .add r[71] r[80] r[83], .mul r[72] r[80] r[210],
   .add r[72] r[212] r[72], .add r[73] r[213] r[80], .add r[75] r[81] r[83]]

def bumpOps : Ops := [.add r[81] r[61] r[83]]

def batchBody : Text := .seq (block selectOps) (.seq core (block bumpOps))
def batchText : Text := .seq (block batchInit) (.whilePos r[80] batchBody)

def batchWrites (dst n k : ℕ) := footprint 84 dst (k*rowLen n)
def batchTicks (n w k : ℕ) := 4 + (k * ((6 + (coreTicks n w + 1)) + 3) + 3)

theorem batch_clean : coinFree (lowered batchText) = true := rfl
theorem batch_size : (lowered batchText).size = 131 := rfl

theorem batchTicks_eq (n w k : ℕ) : batchTicks n w k = k * (ticks n w + 5) + 7 := by
  unfold batchTicks ticks
  ring

def cacheLines (C : LevelReuse.Cache n) (hk : k ≤ n) : ZM k n :=
  fun i => C.entries (i.castLE hk)

def cacheTargets (C : LevelReuse.Cache n) (hk : k ≤ n) : Fin k → ℤ :=
  fun i => C.target (i.castLE hk)

def atRow (C : LevelReuse.Cache n) (T : ZM n n) (hk : k ≤ n) (i : Fin k) :=
  fromCache C T (i.castLE hk)

def tableWords (C : LevelReuse.Cache n) (T : ZM n n) (hk : k ≤ n) :=
  (List.ofFn fun i : Fin k => (atRow C T hk i.rev).words).foldr (· ++ ·) []

theorem tableWords_eq (C : LevelReuse.Cache n) (T : ZM n n) (hk : k ≤ n) :
    tableWords C T hk = (List.ofFn fun i : Fin k => (atRow C T hk i.rev).words).flatten := by
  have eq (xs : List (List ℤ)) : xs.foldr (· ++ ·) [] = xs.flatten := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.foldr_cons, List.flatten_cons, ih]
  exact eq _

/-- Address after copying the first `a` rows. -/
def frontier (p : Pointers) (n a : ℕ) := p.dst + a*rowLen n

def loc (p : Pointers) (n : ℕ) (i : Fin k) : Pointers :=
  ⟨p.line + i.val*n, p.target + i.val, p.matrix, frontier p n i.rev.val⟩

theorem frontier_succ (p : Pointers) (n a : ℕ) :
    frontier p n (a+1) = frontier p n a + rowLen n := by
  simp only [frontier, Nat.succ_mul, Nat.add_assoc]

theorem reverse_index (i : Fin k) : i.rev.val = k-(i.val+1) := by
  rw [Fin.val_rev]

theorem frontier_mono {a b : ℕ} (h : a ≤ b) : frontier p n a ≤ frontier p n b :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem loc_lo (p : Pointers) (n : ℕ) (i : Fin k) : p.dst ≤ (loc p n i).dst :=
  Nat.le_add_right ..

theorem loc_hi (p : Pointers) (n : ℕ) (i : Fin k) :
    (loc p n i).dst + rowLen n ≤ p.dst + k*rowLen n := by
  change frontier p n i.rev.val + rowLen n ≤ frontier p n k
  rw [← frontier_succ]
  exact frontier_mono i.rev.isLt

theorem loc_next (p : Pointers) (n : ℕ) (i : Fin k) :
    (loc p n i).dst + rowLen n = frontier p n (k-i.val) := by
  change frontier p n i.rev.val + rowLen n = _
  rw [← frontier_succ, reverse_index, show k-(i.val+1)+1 = k-i.val by omega]

theorem loc_before (p : Pointers) (n : ℕ) {i j : Fin k} (h : i.val < j.val) :
    (loc p n j).dst + rowLen n ≤ (loc p n i).dst := by
  rw [loc_next]
  change frontier p n (k-j.val) ≤ frontier p n i.rev.val
  rw [reverse_index]
  exact frontier_mono (by omega)

structure BatchLayout (W : Window) (p : Pointers) (n k : ℕ) : Prop where
  lines : Source W p.line (k*n) p.dst (k*rowLen n)
  targets : Source W p.target k p.dst (k*rowLen n)
  matrix : Source W p.matrix (n*n) p.dst (k*rowLen n)
  dst : 257 < p.dst
  top : p.dst + k*rowLen n ≤ W.hi

structure BatchInput (p : Pointers) (C : LevelReuse.Cache n) (T : ZM n n)
    (hk : k ≤ n) (m : Memory) : Prop where
  count : m 210 = (n : ℤ)
  cut : m 211 = (k : ℤ)
  linePtr : m 212 = (p.line : ℤ)
  targetPtr : m 213 = (p.target : ℤ)
  base : m 214 = (p.matrix : ℤ)
  dest : m 215 = (p.dst : ℤ)
  lines : WordsAt m p.line (zm (cacheLines C hk))
  targets : WordsAt m p.target (vw (cacheTargets C hk))
  matrix : WordsAt m p.matrix (zm T)

theorem Source.restrict {a len dst size b s d t : ℕ} (h : Source W a len dst size)
    (lo : a ≤ b) (hi : b+s ≤ a+len) (left : dst ≤ d) (right : d+t ≤ dst+size) :
    Source W b s d t := by
  refine ⟨h.high.trans_le lo, hi.trans h.top, ?_⟩
  have sep := h.sep
  unfold apart at *
  omega

theorem BatchLayout.room (b : BatchLayout W p n k) : 256 < W.hi := by
  have := b.dst
  have := b.top
  omega

theorem line_hi (n : ℕ) (i : Fin k) : i.val*n+n ≤ k*n := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right n i.isLt

theorem BatchLayout.row (b : BatchLayout W p n k) (i : Fin k) : Layout W n (loc p n i) := by
  have lo := loc_lo p n i
  have hi := loc_hi p n i
  refine ⟨b.lines.restrict (Nat.le_add_right ..) ?_ lo hi,
    b.targets.restrict (Nat.le_add_right ..) ?_ lo hi,
    b.matrix.restrict le_rfl le_rfl lo hi, b.dst.trans_le lo, hi.trans b.top⟩
  · change p.line + i.val*n+n ≤ _
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (line_hi n i) _
  · change p.target + i.val+1 ≤ _
    omega

theorem BatchInput.data (d : BatchInput p C T hk m) (i : Fin k) :
    Data (loc p n i) (atRow C T hk i) m :=
  ⟨d.count,d.base,matrix_rows d.lines i,CenterRAM.coord_fields.mp d.targets i,d.matrix⟩

theorem BatchInput.frame (d : BatchInput p C T hk m) (b : BatchLayout W p n k)
    (fr : SameOutside (batchWrites p.dst n k) m u) : BatchInput p C T hk u := by
  have high := b.dst
  have keep (a : ℕ) (lo : 210 ≤ a) (hi : a ≤ 215) : u a = m a :=
    fr a (by rw [batchWrites, mem_footprint]; omega)
  exact ⟨(keep _ le_rfl (by decide)).trans d.count,
    (keep _ (by decide) (by decide)).trans d.cut,
    (keep _ (by decide) (by decide)).trans d.linePtr,
    (keep _ (by decide) (by decide)).trans d.targetPtr,
    (keep _ (by decide) (by decide)).trans d.base,
    (keep _ (by decide) le_rfl).trans d.dest,
    b.lines.frame (by decide : 84 ≤ 100) fr (matrix_length _) d.lines,
    b.targets.frame (by decide : 84 ≤ 100) fr List.length_ofFn d.targets,
    b.matrix.frame (by decide : 84 ≤ 100) fr (matrix_length _) d.matrix⟩

theorem row_sub (p : Pointers) (n : ℕ) (i : Fin k) :
    footprint 70 (loc p n i).dst (rowLen n) ⊆ batchWrites p.dst n k :=
  foot_le (by decide) (loc_lo p n i) (loc_hi p n i)

theorem table_iff :
    WordsAt m p.dst (tableWords C T hk) ↔
      ∀ i : Fin k, WordsAt m (loc p n i).dst (atRow C T hk i).words := by
  rw [tableWords_eq, words_rows _ (stride := rowLen n) (fun i => Row.length _)]
  constructor
  · intro h i
    simpa only [loc, frontier, Fin.rev_rev] using h i.rev
  · intro h i
    simpa only [loc, frontier, Fin.rev_rev] using h i.rev

#print axioms batchText
#print axioms cacheLines
#print axioms tableWords
#print axioms table_iff
end CVPRelease.ShearRAM
