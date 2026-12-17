import ExactCVP.ReleaseCorrInitRun

/-! # Flat word interfaces for the entry and the reusable resident image -/

namespace CVPRelease.CorrInit

open LinftySVP.Algorithm (Memory)
open RSA.RAM.Lib (WordsAt zm)
open RSA.RAM.Lib.Compose (Runs wordsAt_cons wordsAt_nil)
open Edge (RowAt)
open Correction (count)

open CVPBase.Distance (clear denominator)

variable {m n N a : ℕ} {p : Config} {u : Memory}
  {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c : Fin n → ℤ} {us : List (Fin n → ℤ)}

noncomputable def moveWords (us : List (Fin n → ℤ)) : List ℤ := (us.map List.ofFn).flatten

theorem moveWords_length (us : List (Fin n → ℤ)) : (moveWords us).length = us.length*n := by
  induction us with
  | nil => simp [moveWords]
  | cons x xs ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    simpa only [moveWords, List.map_cons, List.flatten_cons, List.length_append, List.length_ofFn,
      Nat.add_right_inj] using ih

theorem moves_iff :
    WordsAt u a (moveWords us) ↔ ∀ i x, us[i]? = some x → RowAt u (a+i*n) x := by
  have eq : moveWords us = zm (Matrix.of us.get) := by
    change (us.map List.ofFn).flatten = (List.ofFn (List.ofFn ∘ us.get)).flatten
    rw [← List.map_ofFn, List.ofFn_get]
  rw [eq, ← Edge.tableAt_iff_words]
  constructor
  · intro table i x get
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp get
    exact table ⟨i, hi⟩
  · intro data i
    exact data i.val _ (List.getElem?_eq_getElem i.isLt)

/-- Integer magnitudes and signs are the exact common-denominator words. -/
def clearedMatrix (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) : List ℤ :=
  zm (Matrix.of fun i j => clear (denominator B t) (B i j))

def clearedTarget (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) : List ℤ :=
  List.ofFn fun i => clear (denominator B t) (t i)

/-- Equivalent list view of the four physical inputs. -/
theorem data_iff :
    Data p B t c us u ↔
      WordsAt u p.matrixBase (clearedMatrix B t) ∧
      WordsAt u p.targetBase (clearedTarget B t) ∧
      WordsAt u (p.cp (count us) n) (List.ofFn c) ∧
      WordsAt u p.moveBase (moveWords us) := by
  rw [clearedMatrix, clearedTarget, ← Edge.tableAt_iff_words, ← Edge.rowAt_iff_words,
    ← Edge.rowAt_iff_words, moves_iff]
  exact ⟨fun h => ⟨h.matrix, h.target, h.current, h.moves⟩,
    fun ⟨mat, tar, row, moves⟩ => ⟨mat, tar, row, moves⟩⟩

def portWords (p : Config) (m n K : ℕ) : List ℤ :=
  [↑m, ↑n, ↑p.base, ↑p.matrixBase, ↑p.targetBase, ↑p.moveBase, ↑K, ↑p.cap]

theorem ports_iff : Ports p m n N u ↔ WordsAt u 100 (portWords p m n N) := by
  simp only [portWords, wordsAt_cons, Nat.reduceAdd, wordsAt_nil, and_true]
  exact ⟨fun h => ⟨h.rows, h.cols, h.base, h.matrix, h.target, h.moves, h.number, h.budget⟩,
    fun ⟨a, b, d, e, f, g, i, j⟩ => ⟨a, b, d, e, f, g, i, j⟩⟩

def descriptorWords (p : Config) (m n N : ℕ) : List ℤ :=
  [↑m, ↑n, ↑p.matrixBase, ↑p.targetBase, ↑(p.coeff N), ↑n, ↑(p.cp N n), ↑(p.up n)]

def registerWords (p : Config) (m n N : ℕ) : List ℤ :=
  descriptorWords p m n N ++ [(p.base : ℤ), ↑N, ↑p.cap]

/-- The eleven live registers, the eight saved words and the full ordered
move table, including repeats. This also applies after a rejected call. -/
theorem Installed.contents (h : Installed p B t c us u) :
    WordsAt u 18 (registerWords p m n (count us)) ∧
    WordsAt u (p.desc (count us)) (descriptorWords p m n (count us)) ∧
    WordsAt u (p.up n) (moveWords (0::us)) ∧
    WordsAt u (p.cp (count us) n) (List.ofFn c) ∧
    WordsAt u p.matrixBase (clearedMatrix B t) ∧ WordsAt u p.targetBase (clearedTarget B t) := by
  have src := h.ready.input.source
  have hd := src.header
  refine ⟨?_, ?_, moves_iff.mpr src.moves, Edge.rowAt_iff_words.mp src.current,
    Edge.tableAt_iff_words.mp src.matrix, Edge.rowAt_iff_words.mp src.target⟩
  · simp only [registerWords, descriptorWords, List.cons_append, List.nil_append,
      wordsAt_cons, Nat.reduceAdd, wordsAt_nil, and_true]
    exact ⟨hd.rows, hd.cols, hd.matrix, hd.target, hd.coeff, hd.stride, src.pointAddr,
      src.movesAddr, hd.table, hd.length, h.cap⟩
  · have all : Registers p m n (count us) u := ⟨hd, src.pointAddr, src.movesAddr, h.cap⟩
    have backup : RowAt u (p.desc (count us)) (values p m n (count us)) :=
      fun i => (h.ready.input.descriptor i.val (by omega)).trans (all.row i)
    exact Edge.rowAt_iff_words.mp backup

/-- Complete entry using the RAM library's flat `WordsAt` convention. -/
theorem from_words (s : Space p m n (count us))
    (ports : WordsAt u 100 (portWords p m n us.length))
    (mat : WordsAt u p.matrixBase (clearedMatrix B t))
    (tar : WordsAt u p.targetBase (clearedTarget B t))
    (current : WordsAt u (p.cp (count us) n) (List.ofFn c))
    (moves : WordsAt u p.moveBase (moveWords us)) :
    Runs (p.window m) initText u (initTicks n) (initWrites p (count us) n)
      (Installed p B t c us) :=
  init_run ⟨ports_iff.mpr ports, s, data_iff.mpr ⟨mat, tar, current, moves⟩⟩

#print axioms Installed.contents
#print axioms from_words

end CVPRelease.CorrInit
