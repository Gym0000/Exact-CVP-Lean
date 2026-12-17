import ExactCVP.ReleaseRouteKey
import ExactCVP.ReleaseShear
import ExactCVP.ReleaseSetupCounters
import ExactCVP.Base
import RSA.RAM.Lib.Matrix.Encoding
import ExactCVP.ReleaseKeyRowPlaced
import ExactCVP.ReleaseKeyRowTests

/-!
# A circular vector key on the charged integer RAM

* `text` is the fixed program, and `code pc` is its 79-instruction fragment.
* `keyRow_run` uses direct per-cell input and output predicates.
* `keyRow_words` uses library buffer encodings for both inputs and the result.
* `keyRow_placed` gives the actual clock, time bound and prefix guarantees.
* `Execution.during` preserves the caller's frame at every intermediate clock.

The six header words at 210 through 215 are d, m, j, the coefficient
pointer, the matrix pointer and the destination pointer. Each coefficient
is one signed integer. Each binary entry occupies one 0/1 word. The write
set is within 20 through 59, control word 256 and the n-word destination.

Compile in order with the suffixes Spec, Dot, Digit, Scan, Setup, Run,
Placed, Tests, then this entry file.
-/

namespace CVPRelease.KeyRow

open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.CircleKeys
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {a : Request} {s : Memory} {w : Window}

def header (a : Request) : List ℤ := [a.d, a.m, a.j, a.src, a.mat, a.dst]

def liftMatrix (a : Request) : ZM a.rows a.m := fun i k => (a.M i k).val

/-- The input ABI using the standard vector and row-major matrix encodings. -/
structure Encoded (a : Request) (s : Memory) : Prop where
  params : WordsAt s 210 (header a)
  x : WordsAt s a.src (vw a.x)
  M : WordsAt s a.mat (zm (liftMatrix a))

theorem encoded_iff : Encoded a s ↔ Stored a s := by
  constructor
  · rintro ⟨params, x, M⟩
    simp only [header, wordsAt_cons, wordsAt_nil, and_true] at params
    refine ⟨params.1, params.2.1, params.2.2.1, params.2.2.2.1, params.2.2.2.2.1,
      params.2.2.2.2.2, ?_, ?_⟩
    · intro i
      simpa [vw] using wordsAt_get x i.val (by rw [vw, List.length_ofFn]; exact i.isLt)
    · intro i k
      have read := wordsAt_get M (finProdFinEquiv (i,k)).val
        (by rw [RSA.RAM.Lib.Matrix.zm_length]; exact (finProdFinEquiv (i,k)).isLt)
      rw [RSA.RAM.Lib.Matrix.zm_get, RSA.RAM.Lib.Matrix.pos_eq, ← Nat.add_assoc] at read
      exact read
  · intro h
    constructor
    · simp only [header, wordsAt_cons, wordsAt_nil, and_true]
      exact ⟨h.dim,h.cols,h.level,h.src,h.mat,h.dst⟩
    · unfold vw
      intro i
      have hi : i.val < a.n := by simpa using i.isLt
      simpa [List.get_eq_getElem] using h.coeff ⟨i.val,hi⟩
    · rw [RSA.RAM.Lib.Matrix.zm_eq]
      intro t
      have ht : t.val < a.rows * a.m := by simpa using t.isLt
      let z : Fin (a.rows * a.m) := ⟨t.val, ht⟩
      have eq : (finProdFinEquiv.symm z).1.val * a.m + (finProdFinEquiv.symm z).2.val =
          t.val := by
        rw [← RSA.RAM.Lib.Matrix.pos_eq, Prod.mk.eta, Equiv.apply_symm_apply]
      have read := h.entry (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2
      rw [Nat.add_assoc, eq] at read
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      exact read

/-- Read both immutable buffers and write the exact reference vector, with
the full caller frame and executed write prefix supplied by `Runs`. -/
theorem keyRow_words (l : Layout a w) (h : Encoded a s) :
    Runs w text s (budget a.n a.m a.j) (writes a) (fun u =>
      WordsAt u a.dst (vw (RouteKey.vectorKey a.M (Shear.order a.d a.m) a.j a.x)) ∧
      Encoded a u ∧ (∀ p, 210 ≤ p → p ≤ 255 → u p = s p) ∧
      ∀ i : Fin a.n, 0 ≤ u (a.dst+i.val) ∧
        u (a.dst+i.val) < (2 : ℤ) ^ RouteKey.residueBits a.j) :=
  (keyRow_run l (encoded_iff.mp h)).result fun _ _ out =>
    ⟨out.words, encoded_iff.mpr out.input, out.kept, out.range⟩

#print axioms text
#print axioms code
#print axioms budget
#print axioms Request.ticks
#print axioms clean
#print axioms run_ticks
#print axioms keyRow_run
#print axioms keyRow_words
#print axioms keyRow_placed
#print axioms Execution.during
#print axioms Tests.root
#print axioms Tests.first
#print axioms Tests.fullTurn
#print axioms Tests.wrapped
#print axioms Tests.scaledCut
#print axioms Tests.emptyProduct
#print axioms Tests.aux
#print axioms Tests.emptyRow
#print axioms Tests.dirty
#print axioms Tests.caller
#print axioms Tests.placed

end CVPRelease.KeyRow
