import ExactCVP.ReleaseQueryRAMPut

/-! # One complete column entry in its physical slot -/

namespace CVPRelease.QueryRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun FitsTable TableAt)
open MatVec (Mat Vec)
open Spec (Basis)
open scoped Matrix
open LinftySVP.Algorithm.Structured.Named.Op (lower)

variable {W : Window} {s u : Memory} {m n p q r w k : ℕ} {e : ℤ}
  {X : Mat m n} {D : Mat n n} {A : Basis m n}

abbrev PairAt := CVPRelease.Input.PairAt

def flat (A : Basis m n) (i : Fin (m*n)) := A i.divNat i.modNat

/-- The smaller frame for one iteration excludes the header and every other
pair, including outputs already completed by earlier iterations. -/
theorem body_run (i : Fin (m*n)) (lay : Layout W p q r m n) (inp : Input p q r e X D s)
    (rep : Represents X e A) (bound : Bounds w e X D) (hw : width m n w ≤ W.width)
    (head : Header r m n s) (cnt : s 237 = ((i.val+1 : ℕ) : ℤ)) :
    Runs W body s (bodyTicks n (width m n w)) (pairWrites (slot r i.val))
      (fun u => u 237 = (i.val : ℤ) ∧
        PairAt u (slot r i.val) (flat (Rect.computeQuery A D) i)) := by
  have rem : (i.val : ℤ) % n = (i.modNat.val : ℤ) := (Int.natCast_emod ..).symm
  obtain ⟨v, select, ix, left, right, live⟩ := select_aux i _ _ i.modNat.isLt
    (Edge.flat_index i) rem lay inp.args head.one cnt
  have sub := local_sub (slot r i.val)
  have ready := inp.keep lay (select.frame.mono (Finset.Subset.trans sub (pair_sub i)))
  obtain ⟨z, scan, val⟩ := dot_exact (lay.stride i.divNat i.modNat)
    (ready.sources _ _ left right) live (bound.left _) (fun a => bound.right a _)
    (acc_le.trans (wide hw))
  have one : z 236 = 1 := (scan.frame 236 (by simp [Edge.mem_edgeWrites])).trans
    ((select.frame 236 (by simp [temps])).trans head.one)
  have den : z 235 = e := (scan.frame 235 (by simp [Edge.mem_edgeWrites])).trans ready.args.denom
  have index := (scan.frame 237 (by simp [Edge.mem_edgeWrites])).trans ix
  have base := (scan.frame 238 (by simp [Edge.mem_edgeWrites])).trans
    ((select.frame 238 (by simp [temps])).trans head.base)
  have red := reduce_run lay.room one val den
    ((bound.dot_bits i.divNat i.modNat).trans acc_le)
    (bound.denom.trans (by unfold width; omega)) (by unfold width; omega) (wide hw)
  obtain ⟨t, l, path, cost, ⟨num, denom, wn, wd⟩, frame, pre⟩ := red
  have reduce : ExactRun W reduceText z t l temps := ⟨path, frame, pre⟩
  obtain ⟨lo, hi⟩ := lay.pair i
  obtain ⟨u, store, a, b, saved⟩ := put_exact (k := i.val) (b := r+2)
    (by unfold slot; omega) lo hi ((frame 236 (by simp [temps])).trans one)
    ((frame 237 (by simp [temps])).trans index) ((frame 238 (by simp [temps])).trans base)
    (wn.trans (wide hw)) (wd.trans (wide hw))
  have temp := temps_pair (slot r i.val)
  have full := (select.enlarge sub).seq ((scan.enlarge (Finset.Subset.trans edge_sub temp)).seq
    ((reduce.enlarge temp).seq store))
  refine ⟨u, _, full.steps, Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_right cost 5) _) _, ⟨saved.trans ((frame 237 (by simp [temps])).trans index),
    ?_⟩, full.frame, full.writes⟩
  rw [flat, ← entry_eq rep bound.pos]
  exact ⟨a.trans num, b.trans denom⟩

#print axioms body_run

end CVPRelease.QueryRAM
