import ExactCVP.ReleaseGridArgsTolerance

/-!
# What the two prefix lengths read

The list base never advances here. Reading fewer rows from the original
base is exactly taking a list prefix, even for a zero-column matrix.
-/

namespace CVPRelease.GridArgs

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)
open Spec (Basis Coeff)
open CVP.Parameters (Schedule hot cold labels table)


variable {m n o d k j : ℕ} {A : Basis m n} {c : Schedule} {s v w : Memory}

/-- Unconditional equality of every high word. -/
def High (s v : Memory) : Prop := ∀ a, 256 < a → v a = s a

theorem high (fr : SameOutside writes s v) : High s v :=
  fun a ha => fr a (by rw [mem_writes]; omega)

theorem tolerance_high (fr : SameOutside toleranceWrites s v) : High s v :=
  fun a ha => fr a (by simp [toleranceWrites]; omega)

theorem High.trans (h : High s v) (g : High v w) : High s w :=
  fun a ha => (g a ha).trans (h a ha)

theorem High.words (h : High s v) (hd : 256 < d) {xs : List ℤ} (data : WordsAt s d xs) :
    WordsAt v d xs :=
  fun i => (h _ (by omega)).trans (data i)

theorem High.grid (h : High s v) (hd : 256 < d)
    (data : WordsAt s d (GridRAM.pack (GridRAM.output A))) :
    WordsAt v d (GridRAM.pack (GridRAM.output A)) := h.words hd data

theorem High.read (h : High s v) (ho : 256 < o) (n k : ℕ) :
    MoveStream.read v n o k = MoveStream.read s n o k := by
  induction k generalizing o with
  | zero => rfl
  | succ k ih =>
    rw [MoveStream.read, MoveStream.read, ih (o := o+n) (by omega)]
    congr 1
    funext i
    exact h (o+i.val) (by omega)

/-- A tape can have a data-dependent stride. Its starting address and the
entire decoded tape are preserved before the induction advances. -/
theorem High.tapes (h : High s v) (ho : 256 < o) (A : Basis m n) (H k : ℕ) :
    MoveStream.tapes A H v o k = MoveStream.tapes A H s o k := by
  induction k generalizing o with
  | zero => rfl
  | succ k ih =>
    have eq : MoveStream.readTape o n H v = MoveStream.readTape o n H s := by
      funext i
      unfold MoveStream.readTape
      rw [h (o+i.val) (by omega)]
    rw [MoveStream.tapes, MoveStream.tapes, eq]
    exact congrArg (List.cons _) (ih (Nat.lt_of_lt_of_le ho (Nat.le_add_right ..)))

theorem read_take (s : Memory) (n o : ℕ) (le : j ≤ k) :
    (MoveStream.read s n o k).take j = MoveStream.read s n o j := by
  induction j generalizing k o with
  | zero => simp [MoveStream.read]
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [MoveStream.read, List.take_succ_cons, ih (o+n) (Nat.le_of_succ_le_succ le), MoveStream.read]

def hotCount (A : Basis m n) (c : Schedule) := Moves.repetitions (height A) (hot c n) 4
def coldCount (A : Basis m n) (c : Schedule) := Moves.repetitions (height A) (cold c n) 4

theorem prefix_bound (A : Basis m n) (c : Schedule) :
    0 < coldCount A c ∧ coldCount A c ≤ hotCount A c :=
  ⟨MoveStream.repetitions_pos .., Moves.repetitions_mono _ _ ((nested c n).1.trans (nested c n).2.1)⟩

/-- Readback functions use only the base and the two physical counts. -/
def hotRows (n : ℕ) (v : ℕ → ℤ) :=
  MoveStream.read v n (v 224).toNat (v 105).toNat

def coldRows (n : ℕ) (v : ℕ → ℤ) :=
  MoveStream.read v n (v 224).toNat (v 127).toNat

structure Samples (A : Basis m n) (c : Schedule) (us : List (Coeff n)) (v : Memory) : Prop where
  whole : hotRows n v = us
  hotPrefix : ForestInput.prefixOf A (v 120).toNat 4 us = us
  coldPrefix : ForestInput.prefixOf A (v 121).toNat 4 us = coldRows n v
  take : us.take (v 127).toNat = coldRows n v
  fullLength : us.length = (v 105).toNat
  shortLength : (coldRows n v).length = (v 127).toNat
  range : 0 < (v 127).toNat ∧ (v 127).toNat ≤ (v 105).toNat

theorem Result.samples (h : Result c n (height A) o v)
    {us : List (Coeff n)} (rows : MoveStream.read v n o (hotCount A c) = us) :
    Samples A c us v := by
  subst us
  have len : (v 105).toNat = hotCount A c := by rw [h.input.total, Int.toNat_natCast]; rfl
  have base : (v 224).toNat = o := by rw [h.input.base, Int.toNat_natCast]
  have short : (v 127).toNat = coldCount A c := by rw [h.counters.shorter, Int.toNat_natCast]; rfl
  have r := prefix_bound A c
  have eq := read_take v n o r.2
  constructor
  · rw [hotRows, base, len]
  · rw [h.counters.upper, Int.toNat_natCast]
    exact read_take v n o (le_refl (hotCount A c))
  · rw [h.counters.lower, Int.toNat_natCast, coldRows, base, short]
    exact eq
  · rw [coldRows, base, short]
    exact eq
  · rw [MoveStream.read_length, len]
  · exact MoveStream.read_length ..
  · rw [len, short]; exact r

theorem Result.original (h : Result c n (height A) o v) (same : High s v) (ho : 256 < o) :
    Samples A c (MoveStream.read s n o (hotCount A c)) v :=
  h.samples (same.read ho n _)

theorem Samples.both {us : List (Coeff n)} (h : Samples A c us v)
    (out : Counters c n (height A) v) :
    hotRows n v = ForestInput.prefixOf A (hot c n) 4 us ∧
    coldRows n v = ForestInput.prefixOf A (cold c n) 4 us := by
  have all := h.hotPrefix
  have part := h.coldPrefix
  rw [out.upper, Int.toNat_natCast] at all
  rw [out.lower, Int.toNat_natCast] at part
  exact ⟨h.whole.trans all.symm, part.symm⟩

/-- The actual row addresses of the shorter read are the same initial
addresses of the full stream. The cold endpoint never exceeds the hot one. -/
theorem Samples.addresses {us : List (Coeff n)} (h : Samples A c us v) :
    (v 224).toNat + (v 127).toNat * n ≤ (v 224).toNat + (v 105).toNat * n ∧
    ∀ i (hi : i < (v 127).toNat),
      (coldRows n v)[i]'(by rw [h.shortLength]; exact hi) =
        us[i]'(by rw [h.fullLength]; exact hi.trans_le h.range.2) := by
  refine ⟨Nat.add_le_add_left (Nat.mul_le_mul_right _ h.range.2) _, ?_⟩
  intro i hi
  simp only [← h.take, List.getElem_take]

#print axioms hotRows
#print axioms coldRows
#print axioms High.tapes
#print axioms Result.original
#print axioms Samples.both
#print axioms Samples.addresses

end CVPRelease.GridArgs
