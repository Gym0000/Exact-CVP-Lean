import ExactCVP.ReleaseRepresentAdapters

/-! # Footprint and data preserved at all prefixes -/

namespace CVPRelease.Represent

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem
open Split (IntTable)
open ScoreRAM (scores)
open ParityKeys (keys)

variable {u m n k j : ℕ} {W : Window} {B : Bases} {X : IntTable m n}
  {V : Fin m → ℤ} {xs : List (Spec.Coeff n)} {s a v : Mem}

theorem mem_gatherRegs : j ∈ gatherRegs ↔
    j = 23 ∨ j = 218 ∨ j = 219 ∨ j = 204 ∨ j = 22 ∨ j = 217 := by
  simp [gatherRegs]

theorem no_parityRegs (high : 256 < j) : j ∉ parityRegs := by
  simp only [parityRegs, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem no_copyWrites (high : 256 < j) (away : j ∉ rg B.dest (k*n)) :
    j ∉ copyWrites B k n := by
  rw [mem_rg] at away
  rw [copyWrites, Finset.mem_union, mem_gatherRegs, DistinctRows.mem_gatherWrites]
  omega

theorem Layout.scratch_high (lay : Layout W B u m n) (mem : j ∈ scratch B u n) : 256 < j := by
  simp only [scratch, Finset.mem_union, mem_rg] at mem
  rcases mem with (h | h) | h
  · exact lay.parity.win.scores.high.trans_le h.1
  · exact lay.parity.win.keys.high.trans_le h.1
  · exact lay.parity.win.high h

theorem Layout.keep_scratch (lay : Layout W B u m n) (hk : k ≤ u)
    (fr : SameOutside (copyWrites B k n) a v) (mem : j ∈ scratch B u n) : v j = a j := by
  have sub : rg B.dest (k*n) ⊆ rg B.dest (u*n) :=
    rg_subset le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)
  exact fr _ (no_copyWrites (lay.scratch_high mem)
    (fun h => Finset.disjoint_left.mp lay.destFree mem (sub h)))

theorem Layout.keep_count (lay : Layout W B u m n)
    (fr : SameOutside (copyWrites B k n) a v) : v 220 = a 220 := by
  have := lay.dest.high
  apply fr
  rw [copyWrites, Finset.mem_union, mem_gatherRegs, DistinctRows.mem_gatherWrites]
  omega

theorem select_high {f : Fin xs.length → ℤ} {w : ℕ} (hs : Edge.Fits w f)
    (high : 256 < j) (mem : j ∈ selectWrites B xs f) : j ∈ scratch B xs.length n := by
  by_contra away
  simp only [scratch, Finset.mem_union, not_or] at away
  have score : j ∉ ScoreRAM.tableWrites B.work.scores xs.length := by
    rw [ScoreRAM.tableWrites, Finset.mem_union, ScoreRAM.mem_lowWrites]
    exact not_or.mpr ⟨by omega, away.1.1⟩
  have work := ParityKeys.high_free high away.1.2 away.2
  rw [selectWrites, Finset.mem_union, Finset.mem_union] at mem
  exact mem.elim score (fun h => h.elim (no_parityRegs high)
    (fun hit => work (ParityKeys.writes_sub hs hit)))

theorem keep_high (hs : Edge.Fits W.width (scores X V xs.get))
    (fr : SameOutside (writes B X V xs) s v) (high : 256 < j)
    (outside : j ∉ scratch B xs.length n) (tail : j ∉ rg B.dest ((ids X V xs).length*n)) :
    v j = s j := by
  apply fr
  rw [writes, Finset.mem_union]
  exact not_or.mpr ⟨fun mem => outside (select_high hs high mem), no_copyWrites high tail⟩

/-- The untouched part of the sparse address space, both unused suffixes
and all three input arrays are protected by the same prefix frame. -/
structure Preserved (B : Bases) (X : IntTable m n) (V : Fin m → ℤ)
    (xs : List (Spec.Coeff n)) (s v : Mem) : Prop where
  matrix : Edge.TableAt v B.matrix X
  target : Edge.RowAt v B.target V
  rows : Edge.TableAt v B.source xs.get
  original : ∀ j ∈ sources B xs.length m n, v j = s j
  sparse : WinnerRAM.Preserved B.work (keys xs) (2^n) (ids X V xs).length s v
  tail : ∀ i, (ids X V xs).length*n ≤ i → i < xs.length*n → v (B.dest+i) = s (B.dest+i)

theorem sparse_frame (lay : Layout W B xs.length m n)
    (hs : Edge.Fits W.width (scores X V xs.get)) (fr : SameOutside (writes B X V xs) s v) :
    WinnerRAM.Preserved B.work (keys xs) (2^n) (ids X V xs).length s v := by
  obtain ⟨b, sel, copy⟩ := ParityKeys.split_frame fr
  obtain ⟨c, score, rest⟩ := ParityKeys.split_frame sel
  obtain ⟨d, link, parity⟩ := ParityKeys.split_frame rest
  have old := ParityKeys.preserved lay.parity hs parity
  have keep (a : ℕ) (mem : a ∈ WinnerRAM.buffers B.work xs.length (2^n))
      (eq : b a = d a) : v a = s a := by
    have high := lay.parity.win.high mem
    have free := Finset.disjoint_right.mp lay.parity.win.scoresFree mem
    rw [mem_rg] at free
    exact (lay.keep_scratch (ids_le xs) copy (Finset.mem_union_right _ mem)).trans
      (eq.trans ((link _ (no_parityRegs high)).trans
        (score _ (by rw [ScoreRAM.mem_tableWrites]; omega))))
  constructor
  · intro a ha absent
    obtain ⟨last, win, best⟩ := old.absent a ha absent
    refine ⟨keep _ ?_ last, keep _ ?_ win, keep _ ?_ best⟩ <;>
      rw [WinnerRAM.mem_buffers, WinnerRAM.mem_tables] <;> omega
  · intro a lo hi
    exact keep _ (WinnerRAM.mem_buffers.mpr (.inr (by omega))) (old.tail a lo hi)

theorem preserved (lay : Layout W B xs.length m n) (input : Input B X V xs s)
    (hs : Edge.Fits W.width (scores X V xs.get)) (fr : SameOutside (writes B X V xs) s v) :
    Preserved B X V xs s v := by
  have hk := Nat.mul_le_mul_right n (ids_le (X := X) (V := V) xs)
  have orig (a : ℕ) (mem : a ∈ sources B xs.length m n) : v a = s a := by
    have high : 256 < a := by
      have := lay.score.xHigh
      have := lay.score.vHigh
      have := lay.score.zHigh
      simp only [sources, Finset.mem_union, mem_rg] at mem
      omega
    have free := Finset.disjoint_left.mp lay.free mem
    rw [Finset.mem_union, not_or, mem_rg] at free
    exact keep_high hs fr high free.1 (by rw [mem_rg]; omega)
  refine ⟨?_, ?_, ?_, orig, sparse_frame lay hs fr, ?_⟩
  · intro i j
    exact (orig _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Edge.row_mem B.matrix i j)))).trans (input.table.xs i j)
  · intro i
    exact (orig _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (mem_rg.mpr (by omega))))).trans (input.table.vs i)
  · intro i j
    exact (orig _ (Finset.mem_union_right _ (Edge.row_mem B.source i j))).trans (input.table.zs i j)
  · intro i lo hi
    have := lay.dest.high
    exact keep_high hs fr (by omega)
      (Finset.disjoint_right.mp lay.destFree (mem_rg.mpr (by omega))) (by rw [mem_rg]; omega)

theorem writes_card (B : Bases) (X : IntTable m n) (V : Fin m → ℤ) (xs : List (Spec.Coeff n)) :
    (writes B X V xs).card ≤ 62 + 6*xs.length + (ids X V xs).length*n := by
  have t : (ScoreRAM.tableWrites B.work.scores xs.length).card ≤ 15 + xs.length :=
    (Finset.card_union_le ..).trans (Nat.add_le_add (by decide) (by simp [rg]))
  have p : (selectWrites B xs (scores X V xs.get)).card ≤ 15 + xs.length + (10+(23+5*xs.length)) :=
    (Finset.card_union_le ..).trans (Nat.add_le_add t
      ((Finset.card_union_le ..).trans (Nat.add_le_add (by decide) (ParityKeys.writes_card ..))))
  have c (k : ℕ) : (copyWrites B k n).card ≤ 6+(8+k*n) :=
    (Finset.card_union_le ..).trans (Nat.add_le_add (by decide)
      ((Finset.card_union_le ..).trans (Nat.add_le_add (by decide) (by simp [rg]))))
  exact ((Finset.card_union_le ..).trans (Nat.add_le_add p (c (ids X V xs).length))).trans
    (by omega)

#print axioms sparse_frame
#print axioms preserved
#print axioms writes_card

end CVPRelease.Represent
