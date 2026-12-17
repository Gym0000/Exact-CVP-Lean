import ExactCVP.ReleaseCleanJointTrim

/-! # Prefix frames for the original buffers and the new workspace -/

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

variable {i j : ℕ} {f : Fin k → ℤ}

def later (c : Params) (dst j : ℕ) (f : Fin k → ℤ) (n : ℕ) :=
  gatherWrites c j ∪ finishWrites c dst f n

theorem later_high (hi : 256 < i) :
    i ∈ later c dst j f n ↔
      i ∈ rg c.scores j ∨ i ∈ rg c.ids k ∨ i ∈ rg dst ((TrimRAM.selected c f).length*n) := by
  simp only [later, gatherWrites, finishWrites, scoreRegs, trimRegs, TrimRAM.footprint,
    TrimRAM.writes, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    DistinctRows.mem_gatherWrites, TrimRAM.mem_indexWrites, TrimRAM.mem_gatherWrites,
    mem_rg, Nat.mul_one]
  omega

theorem later_protected (l : Layout W B c dst u m n)
    (fr : SameOutside (later c dst j f n) s v) (i : ℕ) (lo : 220 < i) (hi : i < 256) :
    v i = s i := by
  have := l.split.scoreHigh
  have := l.split.idsHigh
  have := l.split.dstHigh
  apply fr
  simp only [later, gatherWrites, finishWrites, scoreRegs, trimRegs, TrimRAM.footprint,
    TrimRAM.writes, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    DistinctRows.mem_gatherWrites, TrimRAM.mem_indexWrites, TrimRAM.mem_gatherWrites]
  omega

theorem later_sub (hi : 256 < i) (hj : j ≤ u) (hk : k ≤ u) (h : i ∈ later c dst j f n) :
    i ∈ spare c dst u n := by
  rcases (later_high hi).mp h with a | b | d
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (subrange hj a))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (subrange hk b))
  · exact Finset.mem_union_right _ (subrange
      (Nat.mul_le_mul_right n ((TrimRAM.selected_le c f).trans hk)) d)

theorem Layout.earlier_high (l : Layout W B c dst u m n) (mem : i ∈ earlier B u m n) :
    256 < i := by
  rcases Finset.mem_union.mp mem with first | last
  · rcases Finset.mem_union.mp first with src | scratch
    · have := l.original.score.xHigh
      have := l.original.score.vHigh
      have := l.original.score.zHigh
      simp only [Represent.sources, Finset.mem_union, mem_rg] at src
      omega
    · exact l.original.scratch_high scratch
  · exact l.original.dest.high.trans_le (mem_rg.mp last).1

/-- Even inside a later loop, every high word of the preceding call
agrees with its value at the end of that call. -/
theorem keep_earlier (l : Layout W B c dst u m n) (hj : j ≤ u) (hk : k ≤ u)
    (fr : SameOutside (later c dst j f n) s v) (i : ℕ) (mem : i ∈ earlier B u m n) :
    v i = s i :=
  fr i fun h => Finset.disjoint_left.mp l.free mem (later_sub (l.earlier_high mem) hj hk h)

theorem earlier_of_write (hs : Edge.Fits w (ScoreRAM.scores X V xs.get))
    (hi : 256 < i) (mem : i ∈ Represent.writes B X V xs) :
    i ∈ earlier B xs.length m n := by
  rcases Finset.mem_union.mp mem with sel | copy
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Represent.select_high hs hi sel))
  · have sub := subrange (p := B.dest) (Nat.mul_le_mul_right n (ids_le (X := X) (V := V) xs))
    apply Finset.mem_union_right
    apply sub
    by_contra away
    exact Represent.no_copyWrites hi away copy

theorem old_preserved
    (h : Represent.Preserved B X V xs s y)
    (keep : ∀ i ∈ earlier B xs.length m n, v i = y i) :
    Represent.Preserved B X V xs s v := by
  have src (i : ℕ) (mem : i ∈ Represent.sources B xs.length m n) : v i = y i :=
    keep i (Finset.mem_union_left _ (Finset.mem_union_left _ mem))
  have buf (i : ℕ) (mem : i ∈ WinnerRAM.buffers B.work xs.length (2^n)) : v i = y i :=
    keep i (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ mem)))
  refine ⟨?_, ?_, ?_, fun i hi => (src i hi).trans (h.original i hi), ⟨?_, ?_⟩, ?_⟩
  · intro i j
    exact (src _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Edge.row_mem B.matrix i j)))).trans (h.matrix i j)
  · intro i
    exact (src _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (mem_rg.mpr (by omega))))).trans (h.target i)
  · intro i j
    exact (src _ (Finset.mem_union_right _ (Edge.row_mem B.source i j))).trans (h.rows i j)
  · intro i hi absent
    obtain ⟨last, win, best⟩ := h.sparse.absent i hi absent
    refine ⟨(buf _ ?_).trans last, (buf _ ?_).trans win, (buf _ ?_).trans best⟩ <;>
      rw [WinnerRAM.mem_buffers, WinnerRAM.mem_tables] <;> omega
  · intro i lo hi
    exact (buf _ (WinnerRAM.mem_buffers.mpr (.inr (by omega)))).trans (h.sparse.tail i lo hi)
  · intro i lo hi
    exact (keep _ (Finset.mem_union_right _ (mem_rg.mpr (by omega)))).trans (h.tail i lo hi)

#print axioms later_high
#print axioms keep_earlier
#print axioms old_preserved

end CVPRelease.CleanJoint
