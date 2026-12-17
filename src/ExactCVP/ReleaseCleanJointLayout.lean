import ExactCVP.ReleaseCleanJointCode

/-! # Deriving the two subroutine layouts and score bounds from the input -/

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

theorem winner_count (scale : Scaled A t c.e X V) (xs : List (Coeff n)) :
    (representatives A t xs).length ≤ xs.length := by
  rw [← scale.count xs]
  exact ids_le xs

theorem score_width (wide : width c w m n ≤ W.width) :
    ScoreRAM.scoreWidth w m n ≤ W.width := by
  unfold width payloadWidth at wide
  omega

theorem subrange {i j p : ℕ} (h : i ≤ j) : rg p i ⊆ rg p j :=
  rg_subset le_rfl (Nat.add_le_add_left h _)

theorem Layout.gather (l : Layout W B c dst u m n) (hk : k ≤ u) :
    DistinctRows.GatherLayout W B.work.scores B.work.out c.scores u k 1 := by
  have sub : rg c.scores k ⊆ spare c dst u n :=
    (subrange hk).trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have score : rg B.work.scores u ⊆ earlier B u m n := by
    intro j hj
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_union_left _ hj)))
  have stream : rg B.work.out k ⊆ earlier B u m n := by
    intro j hj
    rw [mem_rg] at hj
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (WinnerRAM.mem_buffers.mpr (.inr (by omega)))))
  have win := l.original.parity.win
  constructor
  · rw [Nat.mul_one]
    exact win.scores
  · exact ⟨win.out.high, (Nat.add_le_add_left hk _).trans win.out.bound⟩
  · rw [Nat.mul_one]
    exact ⟨by have := l.split.scoreHigh; omega, (Nat.add_le_add_left hk _).trans l.scoreEnd⟩
  · rw [Nat.mul_one, Nat.mul_one]
    exact Disjoint.mono score sub l.free
  · rw [Nat.mul_one]
    exact Disjoint.mono stream sub l.free

theorem Layout.trim (l : Layout W B c dst u m n) (hk : k ≤ u)
    (wide : width c w m n ≤ W.width) :
    TrimRAM.TableLayout W c B.dest dst k n (payloadWidth c w m n) := by
  have h := l.split
  have len := Nat.mul_le_mul_right n hk
  unfold width at wide
  exact ⟨⟨h.scoreHigh, h.idsHigh, (Nat.add_le_add_left hk _).trans l.scoreEnd,
      (Nat.add_le_add_left hk _).trans l.idsEnd,
      Disjoint.mono (subrange hk) (subrange hk) h.free, by omega⟩,
    h.srcHigh, h.dstHigh, (Nat.add_le_add_left len _).trans l.original.dest.bound,
    (Nat.add_le_add_left len _).trans l.destEnd, by omega,
    Disjoint.mono (subrange len) (subrange hk) h.sourceIDs,
    Disjoint.mono (subrange len) (subrange len) h.sourceOut,
    Disjoint.mono (subrange hk) (subrange len) h.scoreOut,
    Disjoint.mono (subrange hk) (subrange len) h.idsOut⟩

theorem column_fits (fit : Represent.Fits w X V xs) (wide : width c w m n ≤ W.width) :
    Edge.FitsTable (W.env 0).width (column X V xs) := by
  have hw : W.width ≤ (W.env 0).width := Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)
  exact fun i _ => (fit.scores (score_width wide) i).trans hw

/-- The same ordered lookup that selects rows selects their scores. -/
theorem column_map (scale : Scaled A t c.e X V) (xs : List (Coeff n)) :
    (ids X V xs).map (column X V xs) =
      (representatives A t xs).map (fun r => fun _ : Fin 1 => ScoreRAM.score X V r) := by
  rw [← scale.gather xs, List.map_map]
  rfl

theorem trim_bounds (scale : Scaled A t c.e X V) (fit : Represent.Fits w X V xs) :
    TrimRAM.Bounds c (values X V (representatives A t xs)) (payloadWidth c w m n) ∧
    Edge.FitsTable (payloadWidth c w m n) (representatives A t xs).get := by
  have hs : ScoreRAM.scoreWidth w m n ≤ payloadWidth c w m n := by
    unfold payloadWidth
    omega
  have hw : w ≤ payloadWidth c w m n := by
    unfold ScoreRAM.scoreWidth ScoreRAM.dotWidth at hs
    omega
  have rows (i : Fin (representatives A t xs).length) :
      Edge.Fits w ((representatives A t xs).get i) := by
    have mem := List.get_mem (representatives A t xs) i
    generalize (representatives A t xs).get i = z at mem ⊢
    rw [← scale.gather xs] at mem
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp mem
    exact fit.rows j
  refine ⟨⟨fun i => (ScoreRAM.score_bits fit.matrix fit.target (rows i)).trans hs,
    ?_, ?_, ?_⟩, fun i j => (rows i j).trans hw⟩
  all_goals unfold payloadWidth bitCount FasterSVP.RAM.bits; omega

theorem metric (scale : Scaled A t c.e X V) (qpos : 0 < c.q) (ys : List (Coeff n)) :
    TrimRAM.Represents c A t (margin c) ys (values X V ys) :=
  ⟨scale.pos, qpos, rfl, fun i => scale.value (ys.get i)⟩

#print axioms Layout.gather
#print axioms Layout.trim
#print axioms column_map
#print axioms trim_bounds
#print axioms metric

end CVPRelease.CleanJoint
