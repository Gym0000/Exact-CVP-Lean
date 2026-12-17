import ExactCVP.ReleaseRollPlaced
import ExactCVP.ReleaseRollPlan

/-!
# Resident tapes of arbitrary length

For a list the two words are the folds of consecutive slices. For a
fixed-length tape the same certificate uses the sampler's chunk operation.
Neither representation asks the caller to copy or retag the source.
-/

namespace CVPRelease.Roll
open LinftySVP.Algorithm hiding h
open LinftySVP.Layered.Main
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI

variable {m v : Memory} {src n s t : ℕ} {xs : List Bool}

theorem tagged_take (data : Pilot.B.Tagged m src xs) (n : ℕ) :
    Pilot.B.Tagged m src (xs.take n) := by
  intro i
  have hi := i.isLt.trans_le (List.length_take_le' n xs)
  simpa only [List.get_eq_getElem, List.getElem_take] using data ⟨i.val, hi⟩

theorem tagged_drop (data : Pilot.B.Tagged m src xs) (n : ℕ) :
    Pilot.B.Tagged m (src + n) (xs.drop n) := by
  intro i
  have hi : i.val < xs.length - n := i.isLt.trans_eq List.length_drop
  simpa only [List.get_eq_getElem, List.getElem_drop, Nat.add_assoc] using
    data ⟨n + i.val, by omega⟩

/-- The first n positions, keeping the same offsets as in the resident list. -/
def initial (xs : List Bool) (n : ℕ) (fit : n ≤ xs.length) : Scalar.Tape n :=
  fun i => xs[i.val]'(i.isLt.trans_le fit)

theorem initial_eq (fit : n ≤ xs.length) :
    List.ofFn (initial xs n fit) = xs.take n := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left fit]
  · intro i hi hj
    simp [initial]

theorem initial_words (fit : s + t ≤ xs.length) :
    let r := Scalar.unpack s t (initial xs (s + t) fit)
    (r.1.val, r.2.val) = (Pilot.B.pack (xs.take s), Pilot.B.pack ((xs.drop s).take t)) := by
  have front : Scalar.front s t (initial xs (s + t) fit) = initial xs s (by omega) := rfl
  have back : Scalar.back s t (initial xs (s + t) fit) =
      initial (xs.drop s) t (by rw [List.length_drop]; omega) := by
    funext i
    simp [Scalar.back, initial]
  simp only [Scalar.unpack, word_val, front, back, initial_eq]

variable {w : Window} {q c : ℚ} {p : ℕ}

/-- Postcondition on any resident list at least one block long. -/
structure ListOutput (m v : Memory) (q c : ℚ) (p src : ℕ) (xs : List Bool) : Prop where
  header : Header v q c p
  kept : Preserved m v
  words : Words v (Pilot.B.pack (xs.take (indexSize q c p)))
    (Pilot.B.pack ((xs.drop (indexSize q c p)).take (h p)))
  cursor : v 225 = ((src + blockSize q c p : ℕ) : ℤ)
  source : Pilot.B.Tagged v src xs
  suffix : Pilot.B.Tagged v (src + blockSize q c p) (xs.drop (blockSize q c p))

/-- Only the consumed block must fit within the window. In particular the
tail may be arbitrarily long and its digits are never operands of this call. -/
theorem list_runs (bound : Bounds w src (indexSize q c p) (h p)) (hdr : Header m q c p)
    (base : m 225 = (src : ℤ)) (data : Pilot.B.Tagged m src xs)
    (fit : blockSize q c p ≤ xs.length) :
    Runs w rollText m (ticks (blockSize q c p)) writes (fun v => ListOutput m v q c p src xs) := by
  have first : Pilot.B.Tagged m src (List.ofFn (initial xs (blockSize q c p) fit)) := by
    rw [initial_eq]
    exact tagged_take data _
  apply (roll_runs bound hdr base first).result
  intro v fr out
  have full := tags_of_frame fr bound.high data
  have eq := initial_words (s := indexSize q c p) (t := h p) fit
  refine ⟨out.header, out.kept, ?_, out.cursor, full, tagged_drop full _⟩
  exact ⟨out.words.index.trans (congrArg (fun a => (a.1 : ℤ)) eq),
    out.words.coin.trans (congrArg (fun a => (a.2 : ℤ)) eq)⟩

/-- A typed suffix starts under the returned cursor. Both the complete
source and the suffix are still tagged in the output memory. -/
theorem suffix_runs {x : Scalar.Tape (blockSize q c p + n)}
    (bound : Bounds w src (indexSize q c p) (h p)) (hdr : Header m q c p)
    (base : m 225 = (src : ℤ)) (data : Pilot.B.Tagged m src (List.ofFn x)) :
    Runs w rollText m (ticks (blockSize q c p)) writes (fun v =>
      OutputAt m v q c p src (Scalar.front (blockSize q c p) n x) ∧
      Pilot.B.Tagged v src (List.ofFn x) ∧
      Pilot.B.Tagged v (src + blockSize q c p) (List.ofFn (Scalar.back (blockSize q c p) n x))) := by
  apply (roll_runs bound hdr base (tagged_split data).1).result
  intro v fr out
  have full := tags_of_frame fr bound.high data
  exact ⟨out, full, (tagged_split full).2⟩

/-- The exact positions addressed by a block of a flat tape, including
the last block and all blocks after an earlier rejection. -/
theorem tagged_chunk {x : Scalar.Tape (n * s)} (data : Pilot.B.Tagged m src (List.ofFn x))
    (i : Fin n) :
    Pilot.B.Tagged m (src + i.val * s) (List.ofFn (Scalar.chunk x i)) := by
  apply Draw.tagged_ofFn_iff.mpr
  intro j
  rw [Nat.add_assoc]
  exact Draw.tagged_ofFn_iff.mp data ⟨i.val * s + j.val, by
    have := Nat.mul_le_mul_right s i.isLt
    rw [Nat.succ_mul] at this
    omega⟩

end CVPRelease.Roll
