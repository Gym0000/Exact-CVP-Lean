import ExactCVP.ReleaseEdgeSchedule

/-!
# Bounds for every fetched indirect instruction

The old destination words are never loaded. All reads take their values
from the entry memory even when the two source regions overlap.
-/

namespace CVPRelease.Edge

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Chunks (Access indirect)
open Split (IntTable)

variable {W : Window} {m : Memory} {p q out T d w : ℕ} {X Y : IntTable T d}

/-- A load must be from the entry data, a store must have the signed
score for its particular slot, and both must use a high, in-bounds address. -/
def Allowed (W : Window) (m : Memory) (p q out w : ℕ) (X Y : IntTable T d) :
    Option Access → Prop
  | none => True
  | some (.read a z) =>
      256 < a ∧ a < W.hi ∧ (a ∈ rg p (T*d) ∨ a ∈ rg q (T*d)) ∧
      a ∉ rg out (T*T) ∧ m a = z ∧ bits z ≤ w
  | some (.write a z) =>
      256 < a ∧ a < W.hi ∧ a ∈ rg out (T*T) ∧ bits z ≤ accWidth w d ∧
      ∃ i j : Fin T, a = out + i.val*T + j.val ∧ z = Split.intEdge (X i) (Y j)

theorem loopLog_all {n : ℕ} {f : Fin n → Log} {ok : Option Access → Prop}
    (no : ok none) (body : ∀ i, ∀ a ∈ f i, ok a) (j : ℕ) (hj : j ≤ n) :
    ∀ a ∈ loopLog f j hj, ok a := by
  induction j with
  | zero => simp [loopLog, no]
  | succ j ih =>
    rw [loopLog, List.forall_mem_append, List.forall_mem_append, List.forall_mem_append]
    exact ⟨by simp [no], body _, by simp [no], ih _⟩

theorem row_mem (p : ℕ) (i : Fin T) (r : Fin d) :
    p + i.val*d + r.val ∈ rg p (T*d) := by
  rw [Nat.add_assoc, mem_rg]
  exact ⟨Nat.le_add_right .., Nat.add_lt_add_left (flat_bound i r) p⟩

theorem rowLog_allowed (lay : TileLayout W p q out T d) (input : TileInput p q out X Y m)
    (hx : FitsTable w X) (hy : FitsTable w Y) (i j : Fin T) :
    ∀ a ∈ edgeLog (p + i.val*d) (q + j.val*d) (X i) (Y j), Allowed W m p q out w X Y a := by
  have no : Allowed W m p q out w X Y none := trivial
  rw [edgeLog, List.forall_mem_append]
  refine ⟨by simp [no], loopLog_all no ?_ _ _⟩
  intro r
  obtain ⟨⟨lp, hp⟩, ⟨lq, hq⟩⟩ := (lay.rows i j).addresses r
  have xmem := row_mem p i r
  have ymem := row_mem q j r
  have readX : Allowed W m p q out w X Y (some (.read (p + i.val*d + r.val) (X i r))) :=
    ⟨lp, hp, .inl xmem, Finset.disjoint_left.mp lay.pFree xmem, input.xs i r, hx i r⟩
  have readY : Allowed W m p q out w X Y (some (.read (q + j.val*d + r.val) (Y j r))) :=
    ⟨lq, hq, .inr ymem, Finset.disjoint_left.mp lay.qFree ymem, input.ys j r, hy j r⟩
  simp [coordinateLog, no, readX, readY]

theorem tileLog_allowed (lay : TileLayout W p q out T d) (input : TileInput p q out X Y m)
    (hx : FitsTable w X) (hy : FitsTable w Y) :
    ∀ a ∈ tileLog p q out X Y, Allowed W m p q out w X Y a := by
  have no : Allowed W m p q out w X Y none := trivial
  rw [tileLog, List.forall_mem_append]
  refine ⟨by simp [no], loopLog_all no ?_ _ _⟩
  intro k
  rw [cellLog, List.forall_mem_append, List.forall_mem_append]
  have put : Allowed W m p q out w X Y
      (some (.write (out + k.val) (scores X Y k.divNat k.modNat))) := by
    obtain ⟨lo, hi⟩ := lay.slot k
    refine ⟨lo, hi, mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩, scores_fit hx hy _ _,
      k.divNat, k.modNat, ?_, rfl⟩
    rw [Nat.add_assoc, flat_index]
  exact ⟨by simp [no], rowLog_allowed lay input hx hy _ _, by simp [no, put]⟩

/-- A fact about the currently fetched instruction at every reachable tick.
No initial destination value contributes an operand to the computation. -/
theorem tile_indirect_safe (lay : TileLayout W p q out T d) (input : TileInput p q out X Y m)
    (hx : FitsTable w X) (hy : FitsTable w Y) (width : accWidth w d ≤ (W.env 0).width)
    (P : Program) (s : State) (hm : s.mem = m) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered tileText) s.pc)) :
    ∀ k < tileTicks T d, ∀ v ∈ (run P k s).support,
      Allowed W m p q out w X Y (indirect v.mem P[v.pc]?) := by
  intro k hk v hv
  have len : k < (tileLog p q out X Y).length := (tileLog_length ..).symm ▸ hk
  rw [tile_accesses lay input hx hy width P s hm live code k len v hv]
  exact tileLog_allowed lay input hx hy _ (List.getElem_mem len)

#print axioms tile_indirect_safe

end CVPRelease.Edge
