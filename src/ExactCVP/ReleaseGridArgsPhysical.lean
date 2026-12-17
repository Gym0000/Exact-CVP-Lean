import ExactCVP.ReleaseGridArgsCalls

/-!
# Physical postconditions for the two families of calls

The program never looks through an array pointer. Its result can be
interpreted both on the returned memory and on the original high arrays.
A packed grid is needed only for the refinement to physical grid words.
-/

namespace CVPRelease.GridArgs

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)
open Spec (Basis Coeff)
open CVP.Parameters (Schedule hot cold labels table)


variable {m n o H d i : ℕ} {A : Basis m n} {c : Schedule} {s v : Memory}

/-- Decode the unreduced pairs at the caller's grid addresses in storage order. -/
def gridValues (A : Basis m n) (v : ℕ → ℤ) (d : ℕ) :=
  (List.range (GridRAM.count m n (Grid.entryBits A))).map (fun j => ratioAt v (d+2*j))

theorem gridValues_eq (data : WordsAt v d (GridRAM.pack (GridRAM.output A))) :
    gridValues A v d = GridSolve.widths A := by
  unfold gridValues
  change (List.range (GridRAM.count m n (Grid.entryBits A))).map (fun j => ratioAt v (d+2*j)) =
    (GridRAM.output A).map GridSolve.decode
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, List.length_map, GridRAM.output_length]
  · intro j hj hk
    have lt : j < (GridRAM.output A).length := by simpa using hk
    have eq := (GridRAM.pack_iff _).mp data j lt
    rw [List.getElem_map, List.getElem_range, List.getElem_map, GridSolve.decode_eq,
      ratioAt_eq, eq.1, eq.2]
    simp

theorem pair_positive (A : Basis m n) (hi : i < (GridRAM.output A).length) :
    0 < (GridRAM.output A)[i].1 ∧ 0 < (GridRAM.output A)[i].2 := by
  obtain ⟨p, hp, eq⟩ := List.mem_map.mp
    (show (GridRAM.output A)[i] ∈ Grid.squares (Grid.matrixGrid A) from List.getElem_mem hi)
  have valid := Grid.matrixGrid_valid A hp
  rw [← eq]
  exact ⟨Nat.mul_pos valid.1 valid.1, Nat.mul_pos valid.2.1 valid.2.1⟩

/-- The explicit integer formulas use the observed rank, divisor and
original count, without referring to a supplied depth or exponent. -/
theorem Result.formulas (out : Result c n H o v) :
    let a := (v 240).toNat
    let b := a / (v 251).toNat
    let l := b / 100000
    let d := l / 100000
    v 120 = (b : ℤ) ∧ v 121 = (d : ℤ) ∧ v 122 = (l : ℤ) ∧
    v 123 = (((59*a+99)/100 : ℕ) : ℤ) ∧ v 124 = ((a-l : ℕ) : ℤ) ∧
    v 125 = ((128 * 2^l : ℕ) : ℤ) ∧ v 126 = ((32*(a+6) : ℕ) : ℤ) ∧
    v 127 = (((v 105).toNat / 2^(132*(b-d)) : ℕ) : ℤ) := by
  have ctr := out.counters
  rw [out.input.rank, out.input.divisor, out.input.total, Int.toNat_natCast,
    Int.toNat_natCast, Int.toNat_natCast]
  exact ⟨ctr.upper, ctr.lower, ctr.tags, ctr.hotTable, ctr.coldTable,
    ctr.trials.trans (congrArg Nat.cast (pair_count c n)), ctr.forest,
    ctr.shorter.trans (congrArg Nat.cast (quotient c n H).symm)⟩

/-- This postcondition is uniform in the original base. The high-array
view refers to the input memory, even if every scratch word was dirty. -/
structure Physical (A : Basis m n) (c : Schedule) (o : ℕ) (s v : Memory) : Prop where
  result : Result c n (height A) o v
  divisor : 0 < v 251
  frame : SameOutside writes s v
  unchanged : High s v
  rows : Samples A c (hotRows n v) v
  original : 256 < o → Samples A c (MoveStream.read s n o (hotCount A c)) v
  grid : ∀ p, 256 < p → WordsAt s p (GridRAM.pack (GridRAM.output A)) →
    WordsAt v p (GridRAM.pack (GridRAM.output A)) ∧ gridValues A v p = GridSolve.widths A
  shape : ∀ (t : Fin m → ℚ) (search : Warm.Search n PMF),
    (GridOrder.turns A t c (hotRows n v) search).length =
      (coldScales A v).length + (1 + (coldScales A v).length *
        ((hotScales A v).length * (v 125).toNat))
  calls : ∀ (t : Fin m → ℚ) (search : Warm.Search n PMF),
    turns A t v search = GridOrder.turns A t c (hotRows n v) search

theorem physical (hq : 0 < c.q) (fr : SameOutside writes s v)
    (out : Result c n (height A) o v) : Physical A c o s v := by
  have kept := high fr
  have self : Samples A c (hotRows n v) v := by
    apply out.samples
    rw [hotRows, out.input.base, out.input.total, Int.toNat_natCast, Int.toNat_natCast]
    rfl
  refine ⟨out, by rw [out.input.divisor]; exact Int.natCast_pos.mpr hq, fr, kept,
    self, out.original kept, ?_, fun t f => out.counters.shape t f _,
    fun t f => self.turns_eq t f out.counters⟩
  intro p hp data
  have saved := kept.grid hp data
  exact ⟨saved, gridValues_eq saved⟩

theorem physical_exact (hq : 0 < c.q) (h : Input c n (height A) o s) :
    ∃ v, ExactRun (account c n (height A)) text s v (ticks c n) writes ∧ Physical A c o s v := by
  obtain ⟨v, path, out⟩ := execution h
  exact ⟨v, path, physical hq path.frame out⟩

theorem physical_runs (hq : 0 < c.q) (h : Input c n (height A) o s) :
    Runs (account c n (height A)) text s (ticks c n) writes (Physical A c o s) := by
  obtain ⟨v, path, out⟩ := physical_exact hq h
  exact path.runs out

namespace Physical
variable (post : Physical A c o s v)
include post

theorem prefixes (ho : 256 < o) :
    let us := MoveStream.read s n o (Moves.repetitions (height A) (hot c n) 4)
    us = MoveStream.read v n (v 224).toNat (v 105).toNat ∧
    ForestInput.prefixOf A (cold c n) 4 us =
      MoveStream.read v n (v 224).toNat (v 127).toNat ∧
    ForestInput.prefixOf A (hot c n) 4 us = us ∧
    us.take (v 127).toNat = coldRows n v ∧
    (v 224).toNat + (v 127).toNat*n ≤ o + (v 105).toNat*n := by
  intro us
  have sample := post.original ho
  have both := sample.both post.result.counters
  refine ⟨sample.whole.symm, both.2.symm, both.1.symm.trans sample.whole, sample.take, ?_⟩
  have endLe := sample.addresses.1
  rw [post.result.input.base, Int.toNat_natCast] at endLe ⊢
  exact endLe

/-- On the actual saved table, filtering at the two register depths yields
precisely the two lists used in the chronological length formula. -/
theorem filters (hd : 256 < d) (data : WordsAt s d (GridRAM.pack (GridRAM.output A))) :
    (gridValues A v d).filter (GridSolve.allowed A (v 121).toNat) =
      GridSolve.positions A (cold c n) ∧
    (gridValues A v d).filter (GridSolve.allowed A (v 120).toNat) =
      GridSolve.positions A (hot c n) := by
  rw [(post.grid d hd data).2, post.result.counters.lower, post.result.counters.upper,
    Int.toNat_natCast, Int.toNat_natCast]
  exact ⟨rfl, rfl⟩

theorem chronological (ho : 256 < o) (t : Fin m → ℚ) (search : Warm.Search n PMF) :
    let us := MoveStream.read s n o (hotCount A c)
    turns A t v search = GridOrder.turns A t c us search ∧
    (turns A t v search).length =
      (coldScales A v).length + (1 + (coldScales A v).length *
        ((hotScales A v).length * (v 125).toNat)) ∧
    GridSolve.walk A t RecPlan.fair c us search =
      (FirstFold.seqP (turns A t v search)).map (CleanList.choose A t) := by
  have samp := post.original ho
  have out := post.result.counters
  exact ⟨samp.turns_eq t search out, by rw [post.calls, post.shape], samp.order t search out⟩

end Physical

#print axioms gridValues
#print axioms gridValues_eq
#print axioms Result.formulas
#print axioms physical_runs
#print axioms Physical.prefixes
#print axioms Physical.filters
#print axioms Physical.chronological

end CVPRelease.GridArgs
