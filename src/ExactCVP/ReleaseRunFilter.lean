import ExactCVP.ReleaseGridSwitch
import ExactCVP.ReleaseGridFilter

/-! # Two positive grid scans with the original movement counts still live -/
namespace CVPRelease.GridSwitch
open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Layered (block)
open CVP.Parameters (Schedule hot cold labels table)
open FlagImage (Local)
open Spec (Basis Coeff cvpBits)
open GridFilter (accepted dest)
open ScheduleRAM (budget)
open FilterWidths (top grid)
open Greedy (Tapes replay)
open GramRebase (current)
open RSA.RAM.Lib (WordsAt)

variable {m n L a p b H : ℕ} {s v : State} {P : Program} {c : Schedule}
    {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}

def listAt (A : Basis m n) (d : ℕ) := accepted A d (GridRAM.output A)
def upperBase (A : Basis m n) (c : Schedule) (b : ℕ) :=
  dest A b (cold c n) (GridRAM.output A)
def next (A : Basis m n) (c : Schedule) (b : ℕ) :=
  dest A (upperBase A c b) (hot c n) (GridRAM.output A)

structure Stored (c : Schedule) (A : Basis m n) (H b : ℕ) (s z : State) : Prop where
  counters : GridArgs.Counters c n H z.mem
  coldBase : z.mem 131 = (b:ℤ)
  coldCount : z.mem 132 = ((listAt A (cold c n)).length:ℤ)
  coldWords : WordsAt z.mem b (GridRAM.pack (listAt A (cold c n)))
  hotBase : z.mem 119 = (upperBase A c b:ℤ)
  hotCount : z.mem 115 = ((listAt A (hot c n)).length:ℤ)
  hotWords : WordsAt z.mem (upperBase A c b) (GridRAM.pack (listAt A (hot c n)))
  cursor : z.mem 212 = (next A c b:ℤ)
  stable : ∀ j, j = 105 ∨ 220 ≤ j ∧ j ≤ 255 ∨ 257 ≤ j ∧ j < b ∨
    next A c b ≤ j → z.mem j = s.mem j
  active : z.mem 205 = s.mem 205 ∧ z.mem 210 = s.mem 210

theorem nextBound (A : Basis m n) (c : Schedule) (b : ℕ) :
    b ≤ next A c b ∧ next A c b ≤ b + 4*(GridRAM.output A).length := by
  obtain ⟨w,x⟩ := GridFilter.dest_le A b (cold c n) (GridRAM.output A)
  obtain ⟨y,z⟩ := GridFilter.dest_le A (upperBase A c b) (hot c n) (GridRAM.output A)
  unfold next upperBase at *
  omega

theorem preserved (src : GridFilter.Source a (top A t x) p (grid A x) s.mem)
    (lay : GridFilter.Layout a p b n (grid A x).length)
    (loc : s.mem 110 = (p:ℤ)) (len : s.mem 111 = ((grid A x).length:ℤ))
    (tail : s.mem 212 = (b:ℤ)) (fr : LinftySVP.Algorithm.Structured.SameOutside pre s.mem v.mem)
    {d : ℕ} (test : v.mem 120 = (d:ℤ)) :
    GridFilter.Input a (top A t x) p b d (grid A x) v.mem := by
  have keep (j : ℕ) (hj : 257 ≤ j) : v.mem j = s.mem j := fr _ (by simp [pre];omega)
  refine ⟨⟨(fr 205 (by decide)).trans src.rank,(fr 210 (by decide)).trans src.base,
    TinyFront.materialized_keep lay.cacheHigh src.resident keep,?_⟩,
    ⟨(fr 110 (by decide)).trans loc,(fr 111 (by decide)).trans len,test⟩,
    (fr 212 (by decide)).trans tail⟩
  exact fun i => (keep _ (lay.gridHigh.trans (Nat.le_add_right ..))).trans (src.table i)

theorem execute (full : LinearIndependent ℚ A.col) (hn : 0 < n)
    (src : GridFilter.Source a (top A t x) p (grid A x) s.mem)
    (lay : GridFilter.Layout a p b n (grid A x).length)
    (loc : s.mem 110 = (p:ℤ)) (len : s.mem 111 = ((grid A x).length:ℤ))
    (tail : s.mem 212 = (b:ℤ)) (counters : GridArgs.Counters c n H s.mem)
    (cap : b.size ≤ AfterStream.limit c n (cvpBits A t).length)
    (live : s.halted = false) (site : Guest.Placed P s.pc (program s.pc)) :
    ∃ z, Local P s z (price c s.pc n (cvpBits A t).length) ∧ z.pc = s.pc+332 ∧
      Stored c (replay A x n).basis H b s z := by
  let B := (replay A x n).basis
  let L := (cvpBits A t).length
  let w := width c n L
  have lim : 59*n+99 ≤ w := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have ab : a ≤ b := (Nat.le_add_right ..).trans lay.cacheEnd
  have hi := lay.cacheHigh.trans ab
  unfold program at site
  obtain ⟨u,init,held,d,e⟩ := start counters lim live (Compile.placed_left site)
  have first : Local P s u (budget 6 w).time :=
    ⟨⟨_,Nat.le_mul_of_pos_left _ (by omega),init.run_eq⟩,init.paid,init.live⟩
  have input := preserved src lay loc len tail init.frame d
  have rest := Compile.placed_right site
  rw [show (ScheduleRAM.code (block enter) s.pc).length = 6 from rfl,← init.next] at rest
  obtain ⟨_,v,act,path,pc,alive,_,_,free,bill⟩ := GridFilter.cold_hot c
    (GramRebase.at_stage t x full n) (Greedy.replay_represents A x full n).independent
    hn lay input e init.live (Compile.placed_left rest)
  have fee : GridFilter.dualFee a b (cold c n) (hot c n) n (u.pc+320)
      (GridFilter.fields (top A t x) (grid A x)) (grid A x).length ≤
      FilterPrice.cost c (u.pc+320) n L := by
    have h := FilterPrice.fee full cap ab x (u.pc+320)
    unfold GridFilter.dualFee at h ⊢
    rw [max_comm (cold c n)]
    exact h
  have visit := bill.trans (Nat.add_le_add_left fee _)
  have member : v ∈ (run P (GridFilter.dualSteps B (cold c n) (hot c n) (grid A x)) u).support := by
    erw [path];simp
  have steps := Nat.le_of_add_le_add_left ((PublicCopy.live_ticks member alive).trans visit)
  have mid : Local P u v (FilterPrice.cost c (u.pc+320) n L) := ⟨⟨_,steps,path⟩,visit,alive⟩
  have kept (i : ℕ) (lo : 124 ≤ i) (up : i ≤ 199) := act.execution.frame i (keeps hi lo up)
  have carry : Held c n v.mem :=
    ⟨(kept 128 (by decide) (by decide)).trans held.low,
      (kept 129 (by decide) (by decide)).trans held.bits,
      (kept 130 (by decide) (by decide)).trans held.goal⟩
  have hb : b.size ≤ w := cap.trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))
  have hj : (listAt B (cold c n)).length.size ≤ w := (Setup.size_self _).trans
    ((GridFilter.length_le ..).trans ((FilterWidths.grid_bound full t x).1.trans (Nat.le_add_left ..)))
  have lastSite := Compile.placed_right rest
  rw [dual_length,← pc] at lastSite
  have zpc : v.pc = s.pc+326 := pc.trans (by rw [init.next])
  rw [← zpc] at lastSite
  obtain ⟨z,last,b0,n0,l0,tags,tab⟩ := finish carry lim act.result.cold.base act.result.cold.count
    hb hj alive lastSite
  have done : Local P v z (budget 6 w).time :=
    ⟨⟨_,Nat.le_mul_of_pos_left _ (by omega),last.run_eq⟩,last.paid,last.live⟩
  rw [init.next] at mid
  have same (i : ℕ) (lo : 124 ≤ i) (up : i ≤ 127) : z.mem i = s.mem i :=
    (last.frame _ (by simp [post];omega)).trans
      ((kept i lo (by omega)).trans (init.frame _ (by simp [pre];omega)))
  have high (i : ℕ) (lo : 257 ≤ i) : z.mem i = v.mem i := last.frame _ (by simp [post];omega)
  have span := nextBound (replay A x n).basis c b
  have later : b ≤ upperBase B c b := (GridFilter.dest_le ..).1
  refine ⟨z,(first.join mid).join done,by rw [last.next,zpc],
    ⟨(last.frame 120 (by decide)).trans act.result.hot.ports.depth,l0,tags,tab,
      (same 124 le_rfl (by decide)).trans counters.coldTable,
      (same 125 (by decide) (by decide)).trans counters.trials,
      (same 126 (by decide) (by decide)).trans counters.forest,
      (same 127 (by decide) le_rfl).trans counters.shorter⟩,
    b0,n0,fun i => (high _ (hi.trans (Nat.le_add_right ..))).trans (act.result.cold.table i),
    (last.frame 119 (by decide)).trans act.result.hot.start,
    (last.frame 115 (by decide)).trans act.result.hot.count,
    fun i => (high _ ((hi.trans later).trans (Nat.le_add_right ..))).trans (act.result.hot.table i),
    (last.frame 212 (by decide)).trans free,?_,?_,?_⟩
  · intro j cond
    have off : j = 105 ∨ 220 ≤ j ∧ j ≤ 255 ∨ 257 ≤ j := by omega
    exact (last.frame _ (by simp [post];omega)).trans
      ((act.preserved le_rfl member _ cond).trans (init.frame _ (by simp [pre];omega)))
  · exact (last.frame _ (by decide)).trans (act.result.hot.src.rank.trans src.rank.symm)
  · exact (last.frame _ (by decide)).trans (act.result.hot.src.base.trans src.base.symm)

#print axioms nextBound
#print axioms execute
end CVPRelease.GridSwitch
