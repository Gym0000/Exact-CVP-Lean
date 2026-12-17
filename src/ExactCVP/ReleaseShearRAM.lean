import ExactCVP.ReleaseLevelFields
import ExactCVP.ReleaseCenterRAM
import ExactCVP.ReleaseGramCore
import RSA.RAM.Lib.Scalar.Normalize
import ExactCVP.ReleaseShearRAMCache

/-!
# Sheared cache rows on the deterministic log-cost RAM

* `text` reads n, i, the base of the signed row, the address of the
  target word, the base of the row-major integer matrix and the output
  base in registers 210 through 215. It writes exactly the rational
  row encoding consumed by CenterRAM. The output consists of 2+2n words.
* `batchText` instead takes k in 211, the first k cache rows in 212 and
  the first k targets in 213. The output rows occur in order k-1 down
  to 0. The two entry points preserve all six caller descriptors.
* `runs` and `batch_runs` accept larger caller windows. `release` and
  `batch_release` use the smallest common endpoint of the four arrays.
  Scratch, output and unrelated caller words can contain arbitrary values.
  `CacheAt.single` and `CacheAt.batch` use the same full integer arrays.
* `execution` and `batch_execution` give actual price traces, write prefixes,
  frames and sparse peak bounds at arbitrary placement. `Execution.polynomial`
  gives bounds in terms of n and w when the pointers also fit w bits.
* `level_release`, `rows_release` and `resident_execution` specialize to
  the prepared cache. `read_runs` composes directly with the existing
  center text on a supplied vector. No squared width is computed here.

For an input bound w, the data width is 2w+n+1. The row costs at most
24n²+24nw+63n+24w+63 instructions and the batch costs at most
k times the row bound plus 5k+7. The time charge in `unit_eq` additionally
accounts for the data addresses and the placement of the program.

The divisor and signed products are computed by the program. Its only
auxiliary storage is in registers 20 through 83 and the compiler's control
cell 256. All integer data buffers begin strictly above 257. A bound on
word magnitudes is used only in proofs, never passed to either program.
-/

namespace CVPRelease.ShearRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open CVP.BinaryFiber CVPBase RationalChart

variable {n w k : ℕ} {p : Pointers} {x : Row n} {m : Memory} {s : State}

/-- The mathematical formula, with integer summation before reduction. -/
theorem Row.formula (x : Row n) :
    let D := x.L x.i * x.T x.i x.i
    x.words = CenterRAM.rowWords ((x.b : ℚ) / D)
      (fun j => if x.i.val < j.val then ((∑ l, x.L l * x.T l j : ℤ) : ℚ) / D else 0) := by
  intro D
  rw [Row.words,Row.offset,LevelReuse.div_eq]
  apply congrArg (CenterRAM.rowWords _)
  funext j
  rw [Row.coeff, Row.dot, GramCore.dot_eq, LevelReuse.div_eq, Exact.zero_eq]
  rfl

theorem Fits.output (fit : Fits x w) (z : ℤ) (hz : z ∈ x.words) : bits z ≤ width n w := by
  have small {q : ℚ} (f : Spine.Fits (width n w) q) (hz : z ∈ qw q) :
      bits z ≤ width n w := by
    simp only [qw, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact f.size.1
    · exact f.size.2
  rcases List.mem_append.mp hz with head | tail
  · exact small fit.fields.1 head
  obtain ⟨xs,mem,h⟩ := List.mem_flatten.mp tail
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
  exact small (fit.fields.2 j) h

/-- Complete row with its length, word bounds, input preservation and
a frame extending to all caller storage, even outside the window. -/
theorem release (sep : Separated p n 1) (fit : Fits x w) (d : Input p x m) :
    Runs (window p n w 1) text m (ticks n w) (writes p.dst n) (fun u =>
      WordsAt u p.dst x.words ∧ x.words.length = 2+2*n ∧
      (∀ z ∈ x.words, bits z ≤ width n w) ∧ u 60 = x.divisor ∧
      u 61 = ((p.dst+rowLen n : ℕ) : ℤ) ∧ Input p x u ∧
      ∀ a, 76 ≤ a → a ≠ 256 → a ∉ rg p.dst (rowLen n) → u a = m a) := by
  apply (runs_final (W := window p n w 1) ⟨sep.single w,fit,le_rfl⟩ d).result
  intro u fr out
  refine ⟨out.1,x.length,fit.output,out.2.1,out.2.2.1,
    d.frame (sep.single w) fr,fun a lo ne outside => fr _ ?_⟩
  rw [writes,mem_footprint]
  rw [mem_rg] at outside
  omega

/-- The same state and instruction count work for every enclosing program
with the fragment placed at the entry PC. -/
theorem placed_release (sep : Separated p n 1) (fit : Fits x w) (d : Input p x s.mem)
    (live : s.halted = false) :
    ∃ z steps, Execution (window p n w 1) text s (ticks n w) (writes p.dst n) (57+rowLen n)
      (fun u => WordsAt u p.dst x.words)
      (fun u => Input p x u ∧ WeighAll.HighFrame s.mem (rg p.dst (rowLen n)) u) z steps :=
  execution ⟨sep.single w,fit,le_rfl⟩ d live

theorem table_bits {C : LevelReuse.Cache n} {T : ZM n n} {hk : k ≤ n}
    (fit : ∀ i, Fits (atRow C T hk i) w) (z : ℤ) (hz : z ∈ tableWords C T hk) :
    bits z ≤ width n w := by
  rw [tableWords_eq] at hz
  obtain ⟨xs,mem,h⟩ := List.mem_flatten.mp hz
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
  exact (fit j.rev).output _ h

/-- Continue in the same caller after the exact number of steps certified
by this execution, with no reset of memory, time or peak. -/
theorem Execution.continue_run {W : Window} {prog : Text} {P : Program} {z : State}
    {budget cells steps : ℕ} {E : Finset ℕ} {post keep : Memory → Prop}
    (h : Execution W prog s budget E cells post keep z steps)
    (code : At P s.pc (fragment ctl (lowered prog) s.pc)) (more : ℕ) :
    run P (steps+more) s = run P more z := by
  rw [LinftySVP.Algorithm.run_add,(h.placed P code).1, PMF.pure_bind]

theorem batch_release {C : LevelReuse.Cache n} {T : ZM n n} {hk : k ≤ n}
    (sep : Separated p n k) (fit : ∀ i, Fits (atRow C T hk i) w) (d : BatchInput p C T hk m) :
    Runs (window p n w k) batchText m (batchTicks n w k) (batchWrites p.dst n k) (fun u =>
      WordsAt u p.dst (tableWords C T hk) ∧ (tableWords C T hk).length = k*(2+2*n) ∧
      (∀ z ∈ tableWords C T hk, bits z ≤ width n w) ∧ BatchInput p C T hk u ∧
      ∀ i : Fin k, WordsAt u (loc p n i).dst (atRow C T hk i).words) :=
  (batch_runs (sep.batch w) le_rfl fit d).result fun _ fr out =>
    ⟨out,table_length ..,table_bits fit,d.frame (sep.batch w) fr,table_iff.mp out⟩

variable {d r a J vec : ℕ} {B : Spec.Basis a (15*d+r)} {t : Fin a → ℚ}
  {M : Maps (15*d) r} {i : Fin (15*d+r)} {hk : k ≤ 15*d+r}

/-- Single real level. The two width hypotheses concern just one row
and one target word. The bound for T follows from the cyclic schedule. -/
theorem level_release (full : LinearIndependent ℚ B.col) (sep : Separated p (15*d+r) 1)
    (line : ∀ j, bits ((LevelReuse.prepare B t).entries i j) ≤ w)
    (target : bits ((LevelReuse.prepare B t).target i) ≤ w)
    (input : Input p (fromCache (LevelReuse.prepare B t) (Shear.T M J) i) m) :
    let n := 15*d+r
    let H := levelBits w J
    Runs (window p n H 1) text m (ticks n H) (writes p.dst n) (fun u =>
      WordsAt u p.dst (LevelReuse.words (LevelReuse.prepare B t) M J i) ∧
      WordsAt u p.dst (CenterRAM.rowWords (gsCoordinate (levelMatrix B M J) i t)
        (CenterBits.laterRow i (gsCoeff (levelMatrix B M J) i)))) :=
  level_runs full (sep.single _) (level_sizes _ M J i line target) le_rfl input

/-- The entire cut in exactly the order and encoding of LevelReuse.rows. -/
theorem rows_release (hk : k ≤ 15*d+r) (full : LinearIndependent ℚ B.col)
    (sep : Separated p (15*d+r) k)
    (lines : ∀ i : Fin k, ∀ j, bits ((LevelReuse.prepare B t).entries (i.castLE hk) j) ≤ w)
    (targets : ∀ i : Fin k, bits ((LevelReuse.prepare B t).target (i.castLE hk)) ≤ w)
    (input : BatchInput p (LevelReuse.prepare B t) (Shear.T M J) hk m) :
    let n := 15*d+r
    let H := levelBits w J
    Runs (window p n H k) batchText m (batchTicks n H k) (batchWrites p.dst n k) (fun u =>
      WordsAt u p.dst (LevelReuse.rows (LevelReuse.prepare B t) M J hk) ∧
      ∀ i : Fin k, WordsAt u (loc p n i).dst
        (LevelReuse.words (LevelReuse.prepare B t) M J (i.castLE hk))) :=
  level_rows full (sep.batch _) le_rfl
    (fun i => level_sizes _ M J (i.castLE hk) (lines i) (targets i)) input

/-- A charged writer returning the exact resident input of the reverse
coordinate reader. Its existing descriptors and vector survive every step. -/
theorem resident_execution {W : Window} (hk : k ≤ 15*d+r) (j : Fin k)
    {v : Fin k → ℤ} {y : Fin (15*d+r-k) → ℤ} (full : LinearIndependent ℚ B.col)
    (lay : Layout W (15*d+r) p)
    (sz : Sizes (fromCache (LevelReuse.prepare B t) (Shear.T M J) (j.castLE hk)) w)
    (wide : width (15*d+r) w ≤ W.width)
    (input : Input p (fromCache (LevelReuse.prepare B t) (Shear.T M J) (j.castLE hk)) s.mem)
    (reader : Reader W p.dst vec (ChartBasis.concat (15*d+r) v y) s.mem)
    (live : s.halted = false) :
    let n := 15*d+r
    ∃ z steps, Execution W text s (ticks n w) (writes p.dst n) (57+rowLen n)
      (fun u => CenterRAM.LevelResident u p.dst vec B M J hk t y j v ∧
        WordsAt u p.dst (LevelReuse.words (LevelReuse.prepare B t) M J (j.castLE hk)))
      (fun u => Input p (fromCache (LevelReuse.prepare B t) (Shear.T M J) (j.castLE hk)) u ∧
        Reader W p.dst vec (ChartBasis.concat (15*d+r) v y) u) z steps := by
  have run := level_resident hk full lay sz wide input reader
  obtain ⟨z,steps,c⟩ := WeighAll.charged clean live run
    (keep := fun u => Input p (fromCache (LevelReuse.prepare B t) (Shear.T M J) (j.castLE hk)) u ∧
      Reader W p.dst vec (ChartBasis.concat (15*d+r) v y) u)
    (fun _ fr => ⟨input.frame lay fr,reader.frame lay.dst fr⟩)
  exact ⟨z,steps,execution_of_charged c clean (by decide : 0 < 20) text_flow
    (by decide) (by rw [text_size]; decide) lay.room lay.top live⟩

#print axioms text
#print axioms batchText
#print axioms readText
#print axioms RSA.RAM.Lib.Scalar.normCore
#print axioms Row.words
#print axioms tableWords
#print axioms width
#print axioms ticks
#print axioms batchTicks
#print axioms Row.formula
#print axioms text_flow
#print axioms batch_flow
#print axioms ticks_eq
#print axioms level_fields
#print axioms release
#print axioms placed_release
#print axioms batch_release
#print axioms level_release
#print axioms rows_release
#print axioms resident_execution
#print axioms read_runs
#print axioms batch_execution
#print axioms Execution.polynomial
#print axioms Execution.continue_run
end CVPRelease.ShearRAM
