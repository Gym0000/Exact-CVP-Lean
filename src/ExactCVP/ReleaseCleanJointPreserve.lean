import ExactCVP.ReleaseCleanJointFrame

/-! # Exact suffix guarantees, including failure before the payload copy -/

namespace CVPRelease.CleanJoint

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU,
  run → execute, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open Spec (Basis Coeff)
open Represent (Bases Scaled ids ids_le)
open CleanList (representatives)
open TrimRAM (Params)
open Edge (ExactRun)

variable {W : Window} {B : Bases} {c : Params} {m n u k w dst : ℕ}
  {X : IntTable m n} {V : Fin m → ℤ} {xs : List (Coeff n)}
  {A : Basis m n} {t : Fin m → ℚ} {s y v z : Mem}

theorem writes_eq :
    writes B c dst A t X V xs = Represent.writes B X V xs ∪
      later c dst (ids X V xs).length (values X V (representatives A t xs)) n := by
  rw [writes, scoredWrites, Finset.union_assoc, later]

theorem selected_length (scale : Scaled A t c.e X V) (qpos : 0 < c.q)
    (xs : List (Coeff n)) :
    (TrimRAM.selected c (values X V (representatives A t xs))).length =
      (answer c A t xs).length := by
  rw [answer, ← (metric scale qpos (representatives A t xs)).checked_eq, List.length_map]

/-- The precise portion of new high memory covered by the write certificate.
Overflow can still write provisional IDs, but no output words. -/
theorem spare_writes (l : Layout W B c dst xs.length m n)
    (hs : Edge.Fits w (ScoreRAM.scores X V xs.get))
    (scale : Scaled A t c.e X V) (qpos : 0 < c.q)
    {i : ℕ} (mem : i ∈ spare c dst xs.length n) :
    i ∈ writes B c dst A t X V xs ↔
      i ∈ rg c.scores (representatives A t xs).length ∨
      i ∈ rg c.ids (representatives A t xs).length ∨ i ∈ rg dst ((answer c A t xs).length*n) := by
  have hi : 256 < i := by
    have := l.split.scoreHigh
    have := l.split.idsHigh
    have := l.split.dstHigh
    simp only [spare, Finset.mem_union, mem_rg] at mem
    omega
  have old : i ∉ Represent.writes B X V xs :=
    fun h => Finset.disjoint_left.mp l.free (earlier_of_write hs hi h) mem
  rw [writes_eq, Finset.mem_union, or_iff_right old, later_high hi, scale.count xs,
    selected_length scale qpos xs]

structure Preserved (s : Mem) (B : Bases) (c : Params) (dst : ℕ) (A : Basis m n)
    (t : Fin m → ℚ) (X : IntTable m n) (V : Fin m → ℤ) (xs : List (Coeff n))
    (v : Mem) : Prop where
  original : Represent.Preserved B X V xs s v
  saved : Saved c dst v
  protectedRegs : ∀ i, 220 < i → i < 256 → v i = s i
  other : ∀ i, 256 < i → i ∉ earlier B xs.length m n → i ∉ spare c dst xs.length n → v i = s i
  scoreTail : ∀ i, (representatives A t xs).length ≤ i → i < xs.length →
    v (c.scores+i) = s (c.scores+i)
  idTail : ∀ i, (representatives A t xs).length ≤ i → i < xs.length →
    v (c.ids+i) = s (c.ids+i)
  outputTail : ∀ i, (answer c A t xs).length*n ≤ i → i < xs.length*n →
    v (dst+i) = s (dst+i)

theorem preserved (l : Layout W B c dst xs.length m n) (input : Input B c dst X V xs s)
    (hs : Edge.Fits W.width (ScoreRAM.scores X V xs.get))
    (scale : Scaled A t c.e X V) (qpos : 0 < c.q)
    (fr : SameOutside (writes B c dst A t X V xs) s v) :
    Preserved s B c dst A t X V xs v := by
  have pieces := fr
  rw [writes_eq] at pieces
  obtain ⟨a, old, rest⟩ := ParityKeys.split_frame pieces
  have count := winner_count scale xs
  have len := Nat.mul_le_mul_right n
    ((TrimRAM.selected_le c (values X V (representatives A t xs))).trans count)
  rw [selected_length scale qpos xs] at len
  have reg (i : ℕ) (lo : 220 < i) (hi : i < 256) :=
    (later_protected l rest i lo hi).trans (represent_protected l.original hs old i lo hi)
  have keep := keep_earlier l (ids_le xs) count rest
  have suffix (i : ℕ) (mem : i ∈ spare c dst xs.length n)
      (notScores : i ∉ rg c.scores (representatives A t xs).length)
      (notIDs : i ∉ rg c.ids (representatives A t xs).length)
      (notOut : i ∉ rg dst ((answer c A t xs).length*n)) : v i = s i := by
    apply fr
    rw [spare_writes l hs scale qpos mem]
    exact not_or.mpr ⟨notScores, not_or.mpr ⟨notIDs, notOut⟩⟩
  refine ⟨old_preserved (Represent.preserved l.original input.original hs old) keep,
    input.saved.keep (fun i lo hi => reg i (by omega) (by omega)), reg, ?_, ?_, ?_, ?_⟩
  · intro i hi before after
    apply fr
    rw [writes_eq, Finset.mem_union]
    exact not_or.mpr ⟨fun h => before (earlier_of_write hs hi h),
      fun h => after (later_sub hi (ids_le xs) count h)⟩
  · intro i lo hi
    have mem : c.scores+i ∈ rg c.scores xs.length := mem_rg.mpr (by omega)
    exact suffix _ (Finset.mem_union_left _ (Finset.mem_union_left _ mem))
      (by rw [mem_rg]; omega)
      (fun h => Finset.disjoint_left.mp l.split.free mem (subrange count h))
      (fun h => Finset.disjoint_left.mp l.split.scoreOut mem (subrange len h))
  · intro i lo hi
    have mem : c.ids+i ∈ rg c.ids xs.length := mem_rg.mpr (by omega)
    exact suffix _ (Finset.mem_union_left _ (Finset.mem_union_right _ mem))
      (fun h => Finset.disjoint_right.mp l.split.free mem (subrange count h))
      (by rw [mem_rg]; omega)
      (fun h => Finset.disjoint_left.mp l.split.idsOut mem (subrange len h))
  · intro i lo hi
    have mem : dst+i ∈ rg dst (xs.length*n) := mem_rg.mpr (by omega)
    exact suffix _ (Finset.mem_union_right _ mem)
      (fun h => Finset.disjoint_right.mp l.split.scoreOut mem (subrange count h))
      (fun h => Finset.disjoint_right.mp l.split.idsOut mem (subrange count h))
      (by rw [mem_rg]; omega)

#print axioms spare_writes
#print axioms preserved

end CVPRelease.CleanJoint
