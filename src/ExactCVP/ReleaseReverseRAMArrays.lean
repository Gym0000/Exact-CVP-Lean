import ExactCVP.ReleaseReverseRAMBudget

/-!
# Flat register and array encodings

Each row has the same stride. The two rational arrays can each be
supplied by a single WordsAt assertion, including the empty arrays.
-/

namespace CVPRelease.ReverseRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open ScalarBounds (tapeBound ratBits)
open IntegerReverse (program before tapeBits)

open CVP.BinaryFiber CVPBase RationalChart

variable {d r D k w p H Y left : ℕ} {a : Bases} {W : Window} {m u : Memory}
  {x : Problem d r D k w p}

def Problem.rows (x : Problem d r D k w p) : List ℤ :=
  (List.ofFn fun i : Fin k => x.rowWords i.rev).flatten

def Problem.widths (x : Problem d r D k w p) : List ℤ :=
  (List.ofFn fun i => qw (x.q i)).flatten

def header (a : Bases) (n k w p : ℕ) : List ℤ :=
  [n, a.rows, a.vec, k, a.qs, a.src, tapeBound w p, p]

theorem header_iff {n : ℕ} :
    WordsAt m 248 (header a n k w p) ↔ Registers a n a.rows k w p m := by
  simp only [header, wordsAt_cons, wordsAt_nil, and_true]
  constructor
  · rintro ⟨dim, row, vec, cut, qs, src, stride, prec⟩
    exact ⟨dim, row, vec, cut, qs, src, stride, prec⟩
  · intro h
    exact ⟨h.dim, h.rowPtr, h.vecPtr, h.count, h.qsPtr, h.tapePtr, h.stride, h.prec⟩

theorem array_append {base : ℕ} {xs ys : List ℤ} :
    WordsAt m base (xs ++ ys) ↔ WordsAt m base xs ∧ WordsAt m (base+xs.length) ys := by
  induction xs generalizing base with
  | nil => simp
  | cons a xs ih =>
    rw [List.cons_append, wordsAt_cons, ih, wordsAt_cons, List.length_cons, and_assoc,
      show base+1+xs.length = base+(xs.length+1) by omega]

private theorem records {stride : ℕ} (base : ℕ) (f : Fin k → List ℤ)
    (len : ∀ j, (f j).length = stride) :
    WordsAt m base (List.ofFn f).flatten ↔ ∀ j, WordsAt m (base+j.val*stride) (f j) := by
  induction k generalizing base with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons, array_append, len,
      ih (base+stride) (fun j => f j.succ) (fun j => len _)]
    have shift (j : Fin k) : base+j.succ.val*stride = base+stride+j.val*stride := by
      rw [Fin.val_succ, Nat.succ_mul]
      omega
    constructor
    · rintro ⟨head, tail⟩
      refine Fin.cases ?_ (fun j => ?_)
      · simpa using head
      · rw [shift]
        exact tail j
    · intro h
      exact ⟨by simpa using h 0, fun j => by simpa only [shift] using h j.succ⟩

private theorem records_length {stride : ℕ} (f : Fin k → List ℤ)
    (len : ∀ j, (f j).length = stride) : (List.ofFn f).flatten.length = k*stride := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, len,
      ih (fun j => f j.succ) (fun j => len _), Nat.succ_mul, Nat.add_comm]

theorem Problem.rows_length (x : Problem d r D k w p) :
    x.rows.length = k*(2+2*(15*d+r)) :=
  records_length (fun i : Fin k => x.rowWords i.rev) (fun i => x.row_length i.rev)

theorem Problem.widths_length (x : Problem d r D k w p) :
    x.widths.length = 2*k :=
  (records_length (stride := 2) (fun i => qw (x.q i)) (fun _ => rfl)).trans (Nat.mul_comm ..)

theorem rows_iff :
    WordsAt m a.rows x.rows ↔
    ∀ i : Fin k, WordsAt m (rowAt a.rows (15*d+r) k (i.val+1)) (x.rowWords i) := by
  rw [Problem.rows, records _ _ (fun j => x.row_length j.rev)]
  have shift (i : Fin k) : a.rows+i.rev.val*(2+2*(15*d+r)) =
      rowAt a.rows (15*d+r) k (i.val+1) := by
    rw [Fin.val_rev, rowAt]
  constructor
  · intro h i
    simpa only [shift, Fin.rev_rev] using h i.rev
  · intro h i
    simpa only [← shift, Fin.rev_rev] using h i.rev

theorem widths_iff :
    WordsAt m a.qs x.widths ↔ ∀ i : Fin k, WordsAt m (a.qs+2*i.val) (qw (x.q i)) := by
  rw [Problem.widths, records (stride := 2) _ _ (fun _ => rfl)]
  simp only [Nat.mul_comm _ 2]

theorem input_iff :
    Input x a m ↔ WordsAt m 248 (header a (15*d+r) k w p) ∧
      WordsAt m a.rows x.rows ∧ WordsAt m a.qs x.widths ∧ WordsAt m (a.vec+k) (vw x.y) ∧
      Pilot.B.Tagged m a.src (List.ofFn x.tape) := by
  rw [header_iff, rows_iff, widths_iff]
  constructor
  · exact fun h => ⟨h.regs, h.rows, h.pairs, h.suffix, h.tags⟩
  · rintro ⟨regs, rows, pairs, suf, tags⟩
    exact ⟨⟨rows, pairs, suf, tags⟩, regs⟩

#print axioms header
#print axioms Problem.rows
#print axioms Problem.widths
#print axioms input_iff

end CVPRelease.ReverseRAM
