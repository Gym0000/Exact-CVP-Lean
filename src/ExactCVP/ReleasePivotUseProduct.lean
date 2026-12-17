import ExactCVP.ReleasePivotUseMultiply

/-!
# The inner dot loop and the full physical matrix product
-/

namespace CVPRelease.PivotUse

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
local notation "widthOf" => LinftySVP.Algorithm.bits
local notation "Mem" => LinftySVP.Algorithm.Memory
open Edge (FitsTable TableAt)

open ScoreRAM (tailSum tail_bits tail_start tail_end tail_step)
variable {W : Window} {p q d m n w b : ℕ} {s u : Mem}
    {X : Matrix (Fin m) (Fin n) ℤ} {C : Matrix (Fin n) (Fin n) ℤ}

namespace Dot

structure Cursor (s : Mem) (X : Matrix (Fin m) (Fin n) ℤ) (C : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin m) (j : Fin n) (k : ℕ) (u : Mem) : Prop where
  frame : SameOutside scratch s u
  count : u 81 = k
  acc : u 80 = tailSum (fun l => X i l * C l j) k

theorem Cursor.stable {i : Fin m} {j : Fin n} {k : ℕ} (h : Cursor s X C i j k u) :
    Cursor s X C i j k (u.update ctl 1) := by
  refine ⟨h.frame.update (by simp [scratch]) 1,?_,?_⟩
  · simpa [Finsupp.update_apply,show ctl = 256 from rfl] using h.count
  · simpa [Finsupp.update_apply,show ctl = 256 from rfl] using h.acc

theorem step (lay : MulLayout W q p d m n) (h : Factors q p d X C s)
    (hx : FitsTable w X) (hc : FitsTable b C) (wide : productWidth n w b ≤ (W.env 0).width)
    (i : Fin m) (j : Fin n) (row : s 76 = i.val) (col : s 78 = j.val) (one : s 79 = 1)
    (k : Fin n) (cur : Cursor s X C i j (k.val+1) u) :
    Runs W body u 11 scratch (Cursor s X C i j k.val) := by
  have sub : {81} ∪ ({90,91} ∪ ({90,92} ∪ {80,91})) ⊆ scratch := by
    intro x hit
    simp [scratch] at hit ⊢
    omega
  have wsum : w+b ≤ (W.env 0).width := (Nat.le_add_right ..).trans wide
  have o := (cur.frame 79 (by decide)).trans one
  refine Read.widen (t := 1+(4+(4+2))) ?_ sub le_rfl
  apply (dec_run lay.output k cur.count o).seq
  intro t ft idx
  have saved := cur.frame.trans (ft.mono (by simp [scratch]))
  have fac := h.keep lay (saved.mono (Grid.scratch_sub ..))
  have readX : t (addr q n i.val k.val) = X i k := fac.left i k
  have lhs := fetch_run 91 204 200 76 81 i k (by decide) (by decide)
    lay.leftHigh lay.leftRoom fac.header.left fac.header.dim
    ((saved 76 (by decide)).trans row) idx (by rw [readX]; exact (hx i k).trans (by omega))
  apply lhs.seq
  intro a fa va
  have saved' := saved.trans (fa.mono (by decide))
  have fac' := h.keep lay (saved'.mono (Grid.scratch_sub ..))
  have readC : a (addr p n k.val j.val) = C k j := fac'.right k j
  have rhs := fetch_run 92 202 200 81 78 k j (by decide) (by decide)
    lay.rightHigh lay.rightRoom fac'.header.right fac'.header.dim
    ((fa 81 (by decide)).trans idx) ((saved' 78 (by decide)).trans col)
    (by rw [readC]; exact (hc k j).trans (by omega))
  apply rhs.seq
  intro v fv vv
  have acc := (fv 80 (by decide)).trans ((fa 80 (by decide)).trans
    ((ft 80 (by decide)).trans cur.acc))
  apply (mac_run (Grid.room lay.output) ((fv 91 (by decide)).trans (va.trans readX))
    (vv.trans readC) acc (hx i k) (hc k j)
    ((tail_bits (term_width hx hc i j) (k.val+1)).trans wide) wsum).result
  intro y fy out
  refine ⟨(saved'.trans (fv.mono (by decide))).trans (fy.mono (by decide)),
    (fy 81 (by decide)).trans ((fv 81 (by decide)).trans ((fa 81 (by decide)).trans idx)),?_⟩
  rw [tail_step]
  exact out

theorem run (lay : MulLayout W q p d m n) (h : Factors q p d X C s)
    (hx : FitsTable w X) (hc : FitsTable b C) (wide : productWidth n w b ≤ (W.env 0).width)
    (i : Fin m) (j : Fin n) (row : s 76 = i.val) (col : s 78 = j.val) (one : s 79 = 1) :
    Runs W code s (cost n) scratch
      (fun v => v 80 = (X*C) i j ∧ widthOf ((X*C) i j) ≤ (W.env 0).width) := by
  apply (init_run lay.output h.header.dim).seq_same
  intro v fv start
  have ready : Cursor s X C i j n v := ⟨fv,start.2,by rw [tail_start]; exact start.1⟩
  have loop : Runs W (.whilePos 81 body) v (n*(11+3)+3) scratch (Cursor s X C i j 0) := by
    apply Runs.countdown (r := 81) (I := Cursor s X C i j) (Grid.room lay.output)
      (by simp [scratch]) lay.output.cols ready (fun _ _ c => c.count) (fun _ _ c => c.stable)
    intro k t hk cur
    exact step lay h hx hc wide i j row col one ⟨k,hk⟩ cur
  apply loop.result
  intro y _ result
  exact ⟨result.acc.trans ((tail_end _).trans Matrix.mul_apply.symm),
    (result_width hx hc i j).trans wide⟩

end Dot

def mulText := Grid.text ⟨203,by decide⟩ ⟨205,by decide⟩ Dot.code
def mulTicks (m n : ℕ) := Grid.ticks m n (Dot.cost n)

structure Multiplied (q p d w b : ℕ) (X : Matrix (Fin m) (Fin n) ℤ)
    (C : Matrix (Fin n) (Fin n) ℤ) (u : Mem) : Prop where
  factors : Factors q p d X C u
  stored : TableAt u d (X*C)
  width : FitsTable (productWidth n w b) (X*C)

theorem mul_run (lay : MulLayout W q p d m n) (h : Factors q p d X C s)
    (hx : FitsTable w X) (hc : FitsTable b C) (wide : productWidth n w b ≤ (W.env 0).width) :
    Runs W mulText s (mulTicks m n) (area d m n) (Multiplied q p d w b X C) := by
  have inner : Grid.Computes W d s (X*C) Dot.code (Dot.cost n) := by
    intro i j v fr row col one
    exact Dot.run lay (h.keep lay fr) hx hc wide i j row col one
  apply (Grid.run (rows := 203) (dst := 205) lay.output (by decide) (by decide)
    h.header.rows h.header.dst h.header.dim inner).result
  exact fun _ fr out => ⟨h.keep lay fr,out,Dot.result_width hx hc⟩

theorem mul_ticks (m n : ℕ) : mulTicks m n = m*(14*n*n + 13*n + 9) + 7 := by
  unfold mulTicks Grid.ticks Dot.cost
  ring

theorem mul_coinFree : RSA.Machine.Primitives.coinFree (lowered mulText) = true := by
  decide +kernel

open LinftySVP.Algorithm renaming State → RamState, Program → Prog, run → ramRun
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

theorem mul_placed {P : Prog} {x : RamState} (lay : MulLayout W q p d m n)
    (h : Factors q p d X C x.mem)
    (hx : FitsTable w X) (hc : FitsTable b C) (wide : productWidth n w b ≤ (W.env 0).width)
    (live : x.halted = false) (here : At P x.pc (fragment ctl (lowered mulText) x.pc)) :
    ∃ y k, Returned W P x y mulText k (mulTicks m n) (area d m n) (Multiplied q p d w b X C) :=
  place (mul_run lay h hx hc wide) live here

#print axioms mulText
#print axioms Dot.step
#print axioms mul_run
#print axioms mul_placed
#print axioms mul_coinFree
end CVPRelease.PivotUse
