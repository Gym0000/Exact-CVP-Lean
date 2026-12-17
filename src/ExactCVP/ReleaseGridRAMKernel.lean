import ExactCVP.ReleaseGridRAMFill

/-! # Returning grid kernel on the original matrix -/

namespace CVPRelease.GridRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open Edge (ExactRun Observed Log)
open Chunks (indirect blockLog)

variable {W : Window} {s u : Memory} {m n g d j i a : ℕ} {q : Grid.Width}

open RSA.Machine.Primitives (coinFree)

variable {p l : ℕ} {A : Basis m n}

/-- Flatten in the machine's numerator-first order, with no division. -/
def pack (qs : List Grid.Width) : List ℤ :=
  qs.flatMap fun q => [(q.1:ℤ), (q.2:ℤ)]

theorem pack_length (qs : List Grid.Width) : (pack qs).length = 2*qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    change ((q.1:ℤ) :: (q.2:ℤ) :: pack qs).length = _
    rw [List.length_cons, List.length_cons, ih, List.length_cons]
    omega

theorem pack_iff (qs : List Grid.Width) :
    WordsAt s d (pack qs) ↔ ∀ k (hk : k < qs.length), PairAt s (d+2*k) qs[k] := by
  induction qs generalizing d with
  | nil => simp [pack]
  | cons q qs ih =>
    change WordsAt s d ((q.1:ℤ) :: (q.2:ℤ) :: pack qs) ↔ _
    rw [wordsAt_cons, wordsAt_cons, ih]
    constructor
    · rintro ⟨x, y, tail⟩ (_|k) hk
      · exact ⟨x, y⟩
      · rw [List.getElem_cons_succ, show d+2*(k+1) = d+1+1+2*k by omega]
        exact tail k (Nat.lt_of_succ_lt_succ hk)
    · intro h
      have head := h 0 (by simp)
      refine ⟨head.1, head.2, ?_⟩
      intro k hk
      rw [show d+1+1+2*k = d+2*(k+1) by omega]
      exact h (k+1) (Nat.succ_lt_succ hk)

def text : Text := .seq prepare fillText

def code (pc : ℕ) : Program := fragment ctl (lowered text) pc

theorem clean : coinFree (lowered text) = true := rfl
theorem prepare_size : (lowered prepare).size = 76 := rfl
theorem fill_size : (lowered fillText).size = 20 := rfl
theorem text_size : (lowered text).size = 96 := rfl

theorem code_length (pc : ℕ) : (code pc).length = 96 := by
  rw [code, LinftySVP.Algorithm.Structured.fragment_length, text_size]

def ticks (m n g : ℕ) := prepTicks m n g + fillTicks (last m n g)

theorem ticks_eq (m n g : ℕ) :
    ticks m n g = 2*(m*n)*(7*g+29) + 6*exponent m n g + 10*last m n g + 51 := by
  unfold ticks prepTicks scanTicks paramTicks fillTicks
  omega

def writes (d l : ℕ) := prepWrites ∪ fillWrites d l

theorem mem_writes :
    a ∈ writes d l ↔ (20 ≤ a ∧ a ≤ 37) ∨ a = 256 ∨ d ≤ a ∧ a < d+2*l := by
  rw [writes, Finset.mem_union, mem_prep, mem_fill]
  omega

/-- The lengths in this proposition are specifications of memory ranges.
Only the four values in Args are passed as registers. -/
structure Layout (W : Window) (m n g p d : ℕ) : Prop where
  srcHigh : 257 < p
  dstHigh : 257 < d
  srcEnd : p+2*(m*n) ≤ W.hi
  dstEnd : d+2*count m n g ≤ W.hi
  sep : Disjoint (rg p (2*(m*n))) (rg d (2*count m n g))
  fit : wordBound m n g ≤ W.width

theorem Args.keep (h : Args m n p d s) (high : 257 < d) (fr : SameOutside (writes d l) s u) :
    Args m n p d u :=
  ⟨(fr 210 (by rw [mem_writes]; omega)).trans h.rows,
   (fr 213 (by rw [mem_writes]; omega)).trans h.cols,
   (fr 211 (by rw [mem_writes]; omega)).trans h.src,
   (fr 212 (by rw [mem_writes]; omega)).trans h.dest⟩

theorem Layout.keep (lay : Layout W m n g p d) (data : WordsAt s p (fields A))
    (fr : SameOutside (writes d (count m n g)) s u) : WordsAt u p (fields A) := by
  apply wordsAt_frame data fr
  rw [fields_length]
  apply Finset.disjoint_left.mpr
  intro a h k
  have apart := Finset.disjoint_left.mp lay.sep k
  have := lay.srcHigh
  rw [mem_rg] at k apart
  rw [mem_writes] at h
  omega

structure Result (A : Basis m n) (p d : ℕ) (s : Memory) : Prop where
  args : Args m n p d s
  input : WordsAt s p (fields A)
  header : Header m n (Grid.entryBits A) s
  table : WordsAt s d (pack (Grid.squares (Grid.matrixGrid A)))
  remaining : s 33 = 0
  cursor : s 34 = ((d+2*(output A).length : ℕ) : ℤ)

theorem Result.at_index (h : Result A p d s) (hi : i < (output A).length) :
    PairAt s (d+2*i) (output A)[i] := (pack_iff (output A)).mp h.table i hi

theorem Result.pair (h : Result A p d s) (hi : i ≤ last m n (Grid.entryBits A)) :
    PairAt s (d+2*i) (Grid.square (Grid.matrixWidth A i)) := by
  have lt : i < (output A).length := by rw [output_length]; exact Nat.lt_succ_of_le hi
  have e := h.at_index lt
  rw [output_at A lt] at e
  exact e

theorem Result.endpoints (h : Result A p d s) :
    let g := Grid.entryBits A
    let k := Grid.steps n (Grid.matrixHeight m n g)
    PairAt s d (Grid.square (Grid.seed n (Grid.denomBits m n g))) ∧
    PairAt s (d+2*k) (Grid.square (Grid.matrixWidth A k)) := by
  refine ⟨?_, h.pair le_rfl⟩
  have e : PairAt s d (term m n (Grid.entryBits A) 0) := h.pair (Nat.zero_le _)
  rw [first_eq] at e
  exact e

theorem Result.widths (h : Result A p d s) (hi : i < (output A).length) :
    bits (s (d+2*i)) ≤ 2*Grid.storedBits n (Grid.matrixHeight m n (Grid.entryBits A)) ∧
    bits (s (d+2*i+1)) ≤ 2*Grid.storedBits n (Grid.matrixHeight m n (Grid.entryBits A)) := by
  have eq := h.at_index hi
  rw [eq.1, eq.2, output_at A hi]
  exact term_bits (Nat.le_of_lt_succ (hi.trans_eq (output_length A)))

theorem result_of_fill (lay : Layout W m n (Grid.entryBits A) p d)
    (args : Args m n p d s) (data : WordsAt s p (fields A))
    (fr : SameOutside (writes d (count m n (Grid.entryBits A))) s u)
    (done : Filling m n (Grid.entryBits A) d 0 u) : Result A p d u := by
  refine ⟨args.keep lay.dstHigh fr, lay.keep data fr, done.header, (pack_iff (output A)).mpr ?_,
    done.cur.left, ?_⟩
  · intro k hk
    rw [output_at A hk]
    exact done.done k (Nat.le_of_lt_succ (hk.trans_eq (output_length A)))
  · rw [output_length]
    exact done.cur.ptr

/-- Complete composable contract in a caller-supplied pricing window. -/
theorem kernel_run (lay : Layout W m n (Grid.entryBits A) p d)
    (args : Args m n p d s) (data : WordsAt s p (fields A)) :
    Runs W text s (ticks m n (Grid.entryBits A)) (writes d (count m n (Grid.entryBits A)))
      (Result A p d) := by
  have path := (prepare_run A lay.srcHigh lay.srcEnd lay.fit args data).seq fun _ fr head =>
    fill_run lay.dstHigh lay.dstEnd lay.fit head ((fr 212 (by decide)).trans args.dest)
  exact path.result fun _ fr => result_of_fill lay args data fr

#print axioms text
#print axioms code
#print axioms ticks
#print axioms wordBound
#print axioms kernel_run

end CVPRelease.GridRAM
