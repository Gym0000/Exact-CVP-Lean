import ExactCVP.ReleaseTrialStockHistory

/-! # Boundaries of the trial input contract -/

namespace CVPRelease.TrialStock

open LinftySVP.Algorithm (Memory State Program)
open RSA.RAM.Lib (WordsAt)
open CVP.Parameters (Schedule Cost Fits HasRate cold hot labels)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open Edge (TableAt RowAt)
open TrialTable (coldPairs hotPairs copies total)
open GridSwitch (upperBase next)

variable {m n F X : ℕ} {A B : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {c : Schedule} {s : State} {u v : Memory}

namespace Boundary
open LinftySVP.Algorithm (bits)
open TurnTable (fallback direct requests read)

def Stale (j : ℕ) : Prop :=
  152 ≤ j ∧ j ≤ 157 ∨ 165 ≤ j ∧ j ≤ 171 ∨ j = 209 ∨ j = 257

theorem excluded (j : ℕ) (hj : Stale j) : ¬ Live j ∧ j < 265 := by
  unfold Stale at hj
  unfold Live
  omega

/-- A chosen stale input can exceed any proposed bound, even the
uniform bound on all the live inputs. -/
theorem dirty (h : Stock c A t x us F v) {j : ℕ} (hj : Stale j) (w : ℕ) :
    let u := v.update j (-((2^w:ℕ):ℤ))
    Stock c A t x us F u ∧ w < bits (u j) := by
  intro u
  have ex := excluded j hj
  refine ⟨h.keep ⟨?_,?_⟩,?_⟩
  · intro i hi
    have ne : i ≠ j := fun eq => ex.1 (eq ▸ hi)
    simp [u,Finsupp.update_apply,ne]
  · intro i lo _
    have ne : i ≠ j := by omega
    simp [u,Finsupp.update_apply,ne]
  · simp only [u,Finsupp.update_apply,ite_true]
    change w < (-((2^w:ℕ):ℤ)).natAbs.size
    rw [Int.natAbs_neg,Int.natAbs_natCast,Nat.size_pow]
    omega

/-- Writing at the old exclusive end and advancing the frontier by one
keeps the entire chronological table. The new word is unrestricted. -/
theorem adjacent (h : Entry c A t x us s) (z : ℤ) :
    let F := atReg s.mem 212
    let u := (s.mem.update F z).update 212 ((F+1:ℕ):ℤ)
    u F = z ∧ Stock c A t x us F u ∧
    NextTurn.Ports u (F+1) n (labels c n) ∧
    read u = read s.mem ∧ atReg u 150 + 3*atReg u 151 + 1 = atReg u 212 := by
  intro F u
  have hi : 265 ≤ F := by
    have d := h.stock.layout.descriptors
    unfold F
    omega
  have stay (i : ℕ) (ne : i ≠ 212) (different : i ≠ F) : u i = s.mem i := by
    simp [u,Finsupp.update_apply,ne,different]
  have fr : Frame F s.mem u := by
    constructor
    · intro i live
      unfold Live at live
      exact stay i (by omega) (by omega)
    · intro i lo lt
      exact stay i (by omega) (by omega)
  have post := h.stock.keep fr
  have ptr : u 212 = ((F+1:ℕ):ℤ) := by simp [u,Finsupp.update_apply]
  have clean : Guest.Clean (F+1) u := fun i le =>
    (stay i (by omega) (by omega)).trans (h.ports.clean i (by change F ≤ i; omega))
  refine ⟨?_,post,post.ports (Nat.le_succ F) ptr clean,?_,?_⟩
  · have ne : F ≠ 212 := by omega
    simp [u,Finsupp.update_apply,ne]
  · rw [post.tables.table.read_eq,h.stock.tables.table.read_eq,fr.reg 131 (by decide)]
  · rw [post.tables.ends.2.2.2.1,atReg_eq ptr]

theorem empty_prefix (h : Movement B c us v) :
    MoveStream.read v n (atReg v 224) 0 = [] ∧
    MoveStream.read v n (atReg v 224) us.length = us :=
  ⟨(h.prefix (Nat.zero_le _)).2.trans List.take_zero,h.read⟩

/-- The two extremes have the same movement readback when the two
counts coincide. -/
theorem equal_lengths (h : Movement B c us v) (eq : v 127 = v 105) :
    GridArgs.coldRows n v = us ∧ TableAt v (atReg v 224) (GridArgs.coldRows n v).get := by
  refine ⟨?_,h.both.2.2.2.1⟩
  rw [GridArgs.coldRows,eq]
  exact h.samples.whole

theorem empty_cold (h : Tables B c X F v) (empty : v 132 = 0) :
    read v = [fallback] ∧ v 151 = 1 ∧ F = atReg v 150 + 3 ∧
      v (F-3) = 0 ∧ v (F-2) = 0 ∧ v (F-1) = 0 := by
  have len : (coldPairs B c).length = 0 := by
    rw [h.arrays.args.cold] at empty
    exact_mod_cast empty
  have eq : read v = [fallback] := by
    rw [h.table.read_eq,records,requests,len]
    simp
  have tab := h.physical.1
  rw [eq] at tab
  have one : v 151 = 1 := tab.length
  have stop := h.physical.2.2
  rw [eq] at stop
  have data := TrialTable.signed_at tab.data (k := 0) (by decide)
  simp only [List.getElem_cons_zero,Nat.mul_zero,Nat.add_zero,fallback,Nat.cast_zero] at data
  change atReg v 150 + 3*1 = F at stop
  rw [show F-3 = atReg v 150 by omega,show F-2 = atReg v 150+1 by omega,
    show F-1 = atReg v 150+2 by omega]
  exact ⟨eq,one,by omega,data⟩

theorem empty_hot (h : Tables B c X F v) (empty : v 115 = 0) :
    read v = (List.range (atReg v 132)).map (direct X) ++ [fallback] ∧
    atReg v 151 = atReg v 132 + 1 ∧ 0 < v 125 := by
  have len : (hotPairs B c).length = 0 := by
    rw [h.arrays.args.hot] at empty
    exact_mod_cast empty
  rw [h.table.read_eq,records,TurnTable.requests_eq,atReg_eq h.count,TrialTable.total,
    TurnTable.count,atReg_eq h.arrays.args.cold,len,h.arrays.args.copies]
  simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero,List.range_zero,List.map_nil,
    List.append_nil,true_and]
  exact Int.natCast_pos.mpr (TrialTable.copies_pos ..)

/-- Same rational value, two distinct physical cold addresses, and
two chronological copies of each hot request. -/
theorem copies_at_boundary :
    GridSolve.decode (1,2) = GridSolve.decode (2,4) ∧
    requests 265 2 269 1 2 =
      [direct 265 0,direct 265 1,fallback,
       ⟨2,265,269⟩,⟨2,265,269⟩,⟨2,267,269⟩,⟨2,267,269⟩] := by
  constructor
  · norm_num [GridSolve.decode_eq]
  · rfl

#print axioms dirty
#print axioms adjacent
#print axioms empty_prefix
#print axioms equal_lengths
#print axioms empty_cold
#print axioms empty_hot
#print axioms copies_at_boundary

end Boundary
end CVPRelease.TrialStock
