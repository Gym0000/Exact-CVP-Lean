import ExactCVP.ReleaseReverseRAMArrays

/-!
# Realizability of the resident ABI

This is a logical memory fixture, separate from the RAM program. It
packs the given inputs consecutively and retains the caller's actual
scratch and all initial values in the writable vector prefix.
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

def packed (n k : ℕ) : Bases :=
  let qs := 258+k*(2+2*n)
  let vec := qs+2*k
  ⟨258, vec, qs, vec+n⟩

theorem packed_separate {n : ℕ} (hk : k ≤ n) (w p : ℕ) :
    Separate (packed n k) n k w p := by
  constructor
  all_goals simp only [packed]
  all_goals first | omega | (apply apart_disjoint; unfold apart; omega)

private theorem put (dirty : Memory) (base : ℕ) (xs : List ℤ) :
    ∃ m, WordsAt m base xs ∧ SameOutside (rg base xs.length) dirty m := by
  induction xs generalizing base with
  | nil => exact ⟨dirty, wordsAt_nil _ _, SameOutside.refl _ _⟩
  | cons v xs ih =>
    obtain ⟨u, data, fr⟩ := ih (base+1)
    refine ⟨u.update base v, wordsAt_cons.mpr ⟨by simp, ?_⟩, ?_⟩
    · intro i
      rw [Finsupp.update_apply, ite_eq_right (show base+1+i.val ≠ base by omega)]
      exact data i
    · intro j hj
      simp only [List.length_cons, mem_rg] at hj
      rw [Finsupp.update_apply, ite_eq_right (show j ≠ base by omega)]
      exact fr j (by rw [mem_rg]; omega)

/-- In particular the input predicates have simultaneous witnesses,
even for a tape with billions of tags. No enumeration is needed. -/
theorem packed_input (x : Problem d r D k w p) (dirty : Memory) :
    let a := packed (15*d+r) k
    ∃ m, Input x a m ∧ (∀ j, j < 248 → m j = dirty j) ∧ m 256 = dirty 256 ∧
      m 257 = dirty 257 ∧ (∀ i : Fin k, m (a.vec+i.val) = dirty (a.vec+i.val)) ∧
      ∀ j, a.src + tapeBits k w p ≤ j → m j = dirty j := by
  intro a
  let old := fun i : Fin k => dirty (a.vec+i.val)
  let tags := fun i => Pilot.B.tag (x.tape i)
  let words := header a (15*d+r) k w p ++ ([dirty 256, dirty 257] ++
    (x.rows ++ (x.widths ++ (vw old ++ (vw x.y ++ vw tags)))))
  obtain ⟨m, data, fr⟩ := put dirty 248 words
  have len : 248 + words.length = a.src + tapeBits k w p := by
    simp only [words, List.length_append, header, List.length_cons, List.length_nil,
      x.rows_length, x.widths_length, vw, List.length_ofFn, a, packed]
    have := x.hk
    omega
  simp only [words, array_append, show (header a (15*d+r) k w p).length = 8 from rfl,
    show [dirty 256, dirty 257].length = 2 from rfl, x.rows_length, x.widths_length,
    show (vw old).length = k from List.length_ofFn,
    show (vw x.y).length = 15*d+r-k from List.length_ofFn] at data
  obtain ⟨reg, gap, rows, pairs, vec, suf, tape⟩ := data
  rw [wordsAt_cons, wordsAt_cons] at gap
  have tagsAt : WordsAt m a.src (vw tags) := by
    have e : a.src = a.vec+k+(15*d+r-k) := by
      have := x.hk
      change a.vec+(15*d+r) = _
      omega
    rw [e]
    exact tape
  have entry : Input x a m := input_iff.mpr ⟨reg, rows, pairs, suf,
    Draw.tagged_ofFn_iff.mpr (CenterRAM.coord_fields.mp tagsAt)⟩
  exact ⟨m, entry, fun j hj => fr j (by rw [mem_rg]; omega), gap.1, gap.2.1,
    CenterRAM.coord_fields.mp vec, fun j hj => fr j (by rw [mem_rg]; omega)⟩

#print axioms packed
#print axioms packed_input

end CVPRelease.ReverseRAM
