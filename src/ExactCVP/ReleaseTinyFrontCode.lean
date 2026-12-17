import ExactCVP.ReleaseRawCache
import ExactCVP.ReleaseProjectRows
import ExactCVP.ReleaseAdjCheck

/-!
# The positive-rank front end

The three library fragments are separated by straight-line register transfers.
Every address is computed by the machine. The proof uses one window from
the reset through the last comparison.
-/

namespace CVPRelease.TinyFront

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Data Column)
open FlagLayout (Bases Layout Header)
open Edge (ExactRun)
open CVP.Parameters (Schedule)

open RSA.Machine.Primitives

def resetOps : Ops := [.const r[247] 0]

/-- Save the row copy and the original packed target before 232 is reused.
Pass the original two bases and the new free address to the cache builder. -/
def rawOps : Ops :=
  [.add r[250] r[232] r[255], .mul r[251] r[240] r[241], .add r[251] r[244] r[251],
   .add r[215] r[244] r[255], .add r[216] r[245] r[255], .add r[217] r[239] r[255]]

/-- The check consumes 210 and 211 and leaves the next arguments in place. -/
def checkOps : Ops :=
  [.add r[210] r[230] r[255], .add r[211] r[231] r[255],
   .mul r[213] r[230] r[230], .add r[213] r[231] r[213],
   .add r[216] r[232] r[255], .add r[218] r[231] r[255]]

def rowsText : Text :=
  .seq (.seq (block resetOps) ProjectRows.projectText) (block rawOps)

def prepareText : Text := .seq (.seq rowsText RawCache.text) (block checkOps)
def text : Text := .seq prepareText AdjCheck.text
def program := GramRAM.code text

theorem rows_size : (lowered rowsText).size = 139 := rfl
theorem prepare_size : (lowered prepareText).size = 328 := rfl
theorem text_size : (lowered text).size = 358 := rfl
theorem program_length (pc : ℕ) : (program pc).length = 358 := GramRAM.code_length ..
theorem coin_free : coinFree (lowered text) = true := rfl

/-- The subprogram images include their relocated jumps. -/
theorem placement {P : Program} {pc : ℕ} (here : At P pc (program pc)) :
    At P pc (GramRAM.code (block resetOps) pc) ∧
    At P (pc+1) (ProjectRows.program (pc+1)) ∧
    At P (pc+133) (GramRAM.code (block rawOps) (pc+133)) ∧
    At P (pc+139) (RawCache.program (pc+139)) ∧
    At P (pc+322) (GramRAM.code (block checkOps) (pc+322)) ∧
    At P (pc+328) (AdjCheck.program (pc+328)) :=
  ⟨here.first.first.first.first.first, here.first.first.first.first.second,
    here.first.first.first.second, here.first.first.second, here.first.second, here.second⟩

def rowsTicks (m n : ℕ) := 1 + ProjectRows.ticks m n 0 + 6
def prepareTicks (m n : ℕ) := rowsTicks m n + RawCache.ticks m n + 6
def ticks (m n : ℕ) := prepareTicks m n + AdjCheck.ticks n

abbrev q (a : Bases) (m n : ℕ) := ProjectRows.q a m n 0
abbrev f (a : Bases) (m n : ℕ) := ProjectRows.frontier a m n 0
abbrev h (a : Bases) (m n : ℕ) := RawCache.base (f a m n) m n
abbrev d (a : Bases) (m n : ℕ) := RawCache.dest (f a m n) m n
def ybase (a : Bases) (m n : ℕ) := a.cols + n*m
abbrev window (a : Bases) (m n w : ℕ) := RawCache.window (f a m n) m n w

def resetWrites : Finset ℕ := {247}
def rawWrites : Finset ℕ := {250,251,215,216,217}
def checkWrites : Finset ℕ := {210,211,213,216,218}
def rowsWrites (a : Bases) (m n : ℕ) :=
  resetWrites ∪ ProjectRows.writes a m n 0 ∪ rawWrites
def prepareWrites (a : Bases) (m n : ℕ) :=
  rowsWrites a m n ∪ RawCache.writes (f a m n) m n ∪ checkWrites
def writes (a : Bases) (m n : ℕ) := prepareWrites a m n ∪ AdjCheck.writes

variable {a : Bases} {c : Schedule} {L m n w : ℕ} {D : ℤ}
  {X : Data m n} {y : Column m} {A : Spec.Basis m n} {t : Fin m → ℚ}
  {s u v : Memory}

/-- Signed integer entries with the ambient coordinate as the outer index. -/
def Xrow (X : Data m n) : Split.IntTable m n := GramRebase.matrix X

theorem zero_cut (X : Data m n) (y : Column m) :
    GramRebase.projected X y 0 = Xrow X := by
  funext i j
  have e : Pick.offset 0 j = j := Fin.ext (Nat.zero_add _)
  rw [GramRebase.projected, e]
  rfl

theorem q_eq (a : Bases) (m n : ℕ) : q a m n = a.free + n*m + n :=
  ProjectRows.q_eq a m (Nat.zero_le n)

theorem f_eq (a : Bases) (m n : ℕ) : f a m n = q a m n + m*n + n := by
  rw [Nat.mul_comm m, Nat.add_assoc]
  rfl

theorem free_le (a : Bases) (m n : ℕ) : a.free ≤ f a m n := by
  rw [f_eq, q_eq]
  omega

theorem f_le (a : Bases) (m n : ℕ) : f a m n ≤ d a m n :=
  (Nat.le_add_right _ ((n+1)*m)).trans (Nat.le_add_right ..)

theorem raw_layout (lay : Layout L m n a) :
    RawCache.Layout a.cols a.change (f a m n) m n :=
  ⟨lay.colsHigh, (RawCache.of_flag_layout lay).columns,
    lay.transformation.trans (free_le ..)⟩

/-- The target ends below the old frontier. The new rows end before
the trailing vector. All three new regions fit in the same window. -/
structure Regions (a : Bases) (m n : ℕ) : Prop where
  targetHigh : 258 ≤ ybase a m n
  targetEnd : ybase a m n + m ≤ a.change
  targetBelow : ybase a m n < f a m n
  rowStart : a.free ≤ q a m n
  rowHigh : 258 ≤ q a m n
  rowEnd : q a m n + m*n < f a m n
  rowBelow : q a m n < f a m n
  gramEnd : f a m n + (n+1)*m = h a m n
  cacheHigh : 258 ≤ h a m n
  cacheEnd : h a m n + CacheRAM.cells n = d a m n

theorem regions (lay : Layout L m n a) (pos : 0 < n) : Regions a m n := by
  have start : a.free ≤ q a m n := by rw [q_eq]; omega
  have old := ProjectRows.free_high lay
  have last := f_eq a m n
  have col := lay.colsHigh
  have bound : ybase a m n + m ≤ a.change := by
    rw [ybase, Nat.add_assoc]
    exact lay.matrix
  have trans := lay.transformation
  have below : f a m n ≤ h a m n := Nat.le_add_right ..
  exact ⟨col.trans (Nat.le_add_right ..), bound, by omega, start, by omega,
    by omega, by omega, rfl, by omega, rfl⟩

theorem width_pos (rep : GramRebase.Represents X y D A t) (den : bits D ≤ w) : 0 < w :=
  lt_of_lt_of_le (Nat.size_pos.mpr (Int.natAbs_pos.mpr rep.pos.ne')) den

theorem gram_layout (lay : Layout L m n a) (pos : 0 < n) (dim : n ≤ m) (w : ℕ) :
    GramRAM.GramLayout (window a m n w) a.free a.cols m n := by
  have g := ProjectRows.gram_layout lay pos dim w
  have top := f_le a m n
  exact ⟨g.pLow, g.qLow, g.pEnd.trans top, g.qEnd.trans top, g.count.trans top, g.sep⟩

theorem transpose_layout (lay : Layout L m n a) (w : ℕ) :
    ColumnRAM.Layout (window a m n w) (ProjectRows.source a m 0) (n-0) m := by
  have l := ProjectRows.transpose_layout lay 0 w
  exact ⟨l.high, l.stop.trans (f_le a m n), l.rank⟩

theorem check_layout (lay : Layout L m n a) (pos : 0 < n) (w : ℕ) :
    AdjCheck.Layout (window a m n w) (h a m n) n (GramActual.field m n w) := by
  refine ⟨le_trans (by decide) (regions lay pos).cacheHigh, le_rfl, ?_⟩
  simp only [window, RawCache.window, Window.env]
  omega

theorem join {W : Window} {p r : Text} {i j : ℕ} {E F : Finset ℕ}
    (one : ExactRun W p s u i E) (two : ExactRun W r u v j F) :
    ExactRun W (.seq p r) s v (i+j) (E ∪ F) :=
  (one.enlarge Finset.subset_union_left).seq (two.enlarge Finset.subset_union_right)

#print axioms resetOps
#print axioms rawOps
#print axioms checkOps
#print axioms rowsText
#print axioms prepareText
#print axioms text
#print axioms program
#print axioms placement
#print axioms coin_free
#print axioms regions
#print axioms width_pos
#print axioms zero_cut
#print axioms check_layout
end CVPRelease.TinyFront
