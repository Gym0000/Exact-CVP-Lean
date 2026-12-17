import ExactCVP.ReleaseCorrSpaceCost

/-! # Flat register, source, and relocated memory interfaces -/

namespace CVPRelease.CorrSpace

open LinftySVP.Algorithm (Memory Program State run)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Edge (RowAt TableAt)
open CorrInit (clearedMatrix clearedTarget moveWords moves_iff portWords)

variable {m n K R : ℕ} {p : Plan} {u : Memory} {P : Program} {s z y : State}
  {B : Basis m n} {t : Fin m → ℚ} {us roots : List (Coeff n)}

def argWords (p : Plan) (m n K R : ℕ) : List ℤ :=
  [↑m, ↑n, ↑p.matrix, ↑p.target, ↑p.moves, ↑K, ↑p.cap, ↑p.roots, ↑R, ↑p.free]

def outWords (p : Plan) (m n K R : ℕ) : List ℤ :=
  portWords (p.config m n K R) m n K ++
    [(p.roots : ℤ), ↑R, ↑p.free, ↑(p.stop m n K R)]

theorem args_iff : Args p m n K R u ↔ WordsAt u 120 (argWords p m n K R) := by
  simp only [argWords, wordsAt_cons, Nat.reduceAdd, wordsAt_nil, and_true]
  exact ⟨fun h => ⟨h.rows, h.cols, h.matrix, h.target, h.moves, h.number, h.budget, h.input,
    h.count, h.free⟩, fun ⟨a,b,c,d,e,f,g,i,j,k⟩ => ⟨a,b,c,d,e,f,g,i,j,k⟩⟩

theorem prepared_iff : Prepared p m n K R u ↔ WordsAt u 100 (outWords p m n K R) := by
  simp only [outWords, portWords, List.cons_append, List.nil_append, wordsAt_cons,
    Nat.reduceAdd, wordsAt_nil, and_true]
  exact ⟨fun h => ⟨h.ports.rows, h.ports.cols, h.ports.base, h.ports.matrix, h.ports.target,
    h.ports.moves, h.ports.number, h.ports.budget, h.extra.input, h.extra.count, h.extra.output,
    h.extra.next⟩, fun ⟨a,b,c,d,e,f,g,i,j,k,l,r⟩ => ⟨⟨a,b,c,d,e,f,g,i⟩, ⟨j,k,l,r⟩⟩⟩

theorem entry_iff :
    Entry p B t us roots u ↔
      Bounds p m n us.length roots.length ∧
      WordsAt u 120 (argWords p m n us.length roots.length) ∧
      WordsAt u p.matrix (clearedMatrix B t) ∧ WordsAt u p.target (clearedTarget B t) ∧
      WordsAt u p.moves (moveWords us) ∧ WordsAt u p.roots (moveWords roots) := by
  rw [← args_iff, clearedMatrix, clearedTarget, ← Edge.tableAt_iff_words,
    ← Edge.rowAt_iff_words, moves_iff, moves_iff]
  exact ⟨fun h => ⟨h.bounds, h.args, h.matrix, h.target, h.moves, h.rows⟩,
    fun ⟨b,a,x,y,l,r⟩ => ⟨a,b,x,y,l,r⟩⟩

theorem from_words (b : Bounds p m n us.length roots.length)
    (a : WordsAt u 120 (argWords p m n us.length roots.length))
    (x : WordsAt u p.matrix (clearedMatrix B t)) (y : WordsAt u p.target (clearedTarget B t))
    (l : WordsAt u p.moves (moveWords us)) (r : WordsAt u p.roots (moveWords roots)) :
    Runs (window p B t us roots.length) spaceText u (ticks m n us.length)
      (writes p m n us.length roots.length) (Result p B t us roots) :=
  space_run (entry_iff.mpr ⟨b,a,x,y,l,r⟩)

theorem Result.words (h : Result p B t us roots u) :
    WordsAt u 100 (outWords p m n us.length roots.length) ∧
    WordsAt u 120 (argWords p m n us.length roots.length) ∧
    WordsAt u (p.x n us.length roots.length) (clearedMatrix B t) ∧
    WordsAt u (p.y m n us.length roots.length) (clearedTarget B t) ∧
    WordsAt u (p.table m n us.length roots.length) (moveWords us) ∧
    WordsAt u p.roots (moveWords roots) :=
  ⟨prepared_iff.mp ⟨h.raw.ports, h.extra⟩, args_iff.mp h.original.args,
    Edge.tableAt_iff_words.mp h.raw.matrix, Edge.rowAt_iff_words.mp h.raw.target,
    moves_iff.mpr h.raw.moves, moves_iff.mpr h.rows⟩

/-- Each destination word equals the word in the original memory at the
same relative index. This retains repeated rows and works at zero length. -/
structure Copies (p : Plan) (m n K R : ℕ) (u v : Memory) : Prop where
  matrix : ∀ i < m*n, v (p.x n K R + i) = u (p.matrix + i)
  target : ∀ i < m, v (p.y m n K R + i) = u (p.target + i)
  moves : ∀ i < K*n, v (p.table m n K R + i) = u (p.moves + i)

theorem copies (h : Entry p B t us roots s.mem) (e : Execution p B t us roots P s z) :
    Copies p m n us.length roots.length s.mem z.mem := by
  have a : RowAt s.mem p.matrix (flatX B t) := Edge.tableAt_iff_flat.mp h.matrix
  have mat : TableAt z.mem (p.x n us.length roots.length) (ScoreRAM.clearedX B t) :=
    e.output.raw.matrix
  have b : RowAt z.mem (p.x n us.length roots.length) (flatX B t) :=
    Edge.tableAt_iff_flat.mp mat
  have c := rows_flat.mp h.moves
  have d : RowAt z.mem (p.table m n us.length roots.length) (flatMoves us) :=
    rows_flat.mp e.output.raw.moves
  exact ⟨fun i hi => (b ⟨i,hi⟩).trans (a ⟨i,hi⟩).symm,
    fun i hi => (e.output.raw.target ⟨i,hi⟩).trans (h.target ⟨i,hi⟩).symm,
    fun i hi => (d ⟨i,hi⟩).trans (c ⟨i,hi⟩).symm⟩

/-- Even before the last instruction, the original inputs and uninitialized
survivor space remain available. Cleanliness can start at the new frontier. -/
theorem prefix_entry (h : Entry p B t us roots s.mem) (e : Execution p B t us roots P s z)
    {j : ℕ} (hj : j ≤ ticks m n us.length) (hy : y ∈ (run P j s).support) :
    Entry p B t us roots y.mem ∧
    (∀ i < roots.length*n, y.mem (p.free+i) = s.mem (p.free+i)) ∧
    (CleanFrom s.mem (p.stop m n us.length roots.length) →
      CleanFrom y.mem (p.stop m n us.length roots.length)) := by
  have pr := prefix_protected e hj hy
  exact ⟨h.keep pr, fun i hi => pr.answer _ (Nat.le_add_right ..) (Nat.add_lt_add_left hi _),
    pr.cleanFrom le_rfl⟩

#print axioms from_words
#print axioms Result.words
#print axioms copies
#print axioms prefix_entry

end CVPRelease.CorrSpace
