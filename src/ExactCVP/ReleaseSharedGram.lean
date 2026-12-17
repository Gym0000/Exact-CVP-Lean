import ExactCVP.ReleaseAfterStream

/-! # A full current-basis cache at the physical exit of the movement batch -/
namespace CVPRelease.AfterStream
open LinftySVP.Algorithm (State Program Memory bits)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Layered (block)
open FlagImage (Local)
open ScheduleRAM (budget)
open CVP.Parameters (Schedule Cost HasRate Fits)
open Spec (Basis cvpBits Coeff)
open Greedy (Tapes replay)
open FlagLayout (Bases)
open GramRebase (rawWidth current cache)
open RawCache (base dest)
open MoveBank (tracked)

variable {s z : State} {H : Program} {m n f : ℕ} {c : Schedule}
    {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n} {a : Bases} {us : List (Coeff n)}

def limit (c : Schedule) : Cost := fun n L => StreamCharge.cap c n L + L + 2*n + 5

theorem limit_rate {ρ δ : ℝ} (fit : Fits c ρ δ) : HasRate (limit c) 0 :=
  (((StreamCharge.cap_rate fit).add LinkRate.length_rate).add
    (LinkRate.scale_rate 2 LinkRate.rank_rate)).add (LinkRate.const_rate 5)

structure Output (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (us : List (Coeff n)) (f : ℕ) (s z : State) : Prop where
  initial : ∃ a, GridInput.Input c A t x us a f s
  live : z.halted = false
  wf : LinftySVP.Algorithm.WellFormed z
  old : FlagBank.Before f s.mem z.mem
  saved : ∀ j, tracked j → z.mem j = s.mem j
  rank : z.mem 205 = (n:ℤ)
  start : z.mem 210 = (base f m n:ℤ)
  cells : CacheRAM.Materialized (base f m n)
    (cache (Twice.inputDen A t) (current A t x n) (GramScale.rhs A t)) z.mem
  pointer : z.mem 212 = (dest f m n:ℤ)
  clean : Guest.Clean (dest f m n) z.mem
  bound : (dest f m n).size ≤ limit c n (cvpBits A t).length

theorem current_fits (ready : StreamGate.Ready c A t x us s) :
    MoveBank.narrow s (MoveLimits.width c n (cvpBits A t).length) := by
  obtain ⟨_,_,setup,out⟩ := ready
  intro j hj
  rw [out.regs _ hj]
  exact setup.entry.small _ hj

theorem execute (full : LinearIndependent ℚ A.col) (hn : 0 < n)
    (ready : StreamGate.Ready c A t x us s)
    (pl : Guest.Placed H s.pc (program s.pc)) :
    ∃ z f, Local H s z (price c s.pc n (cvpBits A t).length) ∧ z.pc = s.pc+199 ∧
      Output c A t x us f s z := by
  let L := (cvpBits A t).length
  let C := StreamCharge.cap c n L
  let w := width c n L
  obtain ⟨a,f,input⟩ := GridInput.physical full hn ready
  have hf : f.size ≤ C := input.cap
  have e : C ≤ w := by unfold C w width;omega
  have bounded (j : ℕ) (hj : tracked j) : bits (s.mem j) ≤ w :=
    (current_fits ready _ hj).trans (show MoveLimits.width c n L ≤ w by unfold w width;omega)
  have fits : FitsIn w s.mem := by
    refine ⟨bounded 244 ?_,bounded 245 ?_,?_,bounded 220 ?_,bounded 224 ?_,
      bounded 231 ?_,bounded 246 ?_⟩
    all_goals first | (unfold tracked;decide) | (rw [input.p]; exact hf.trans e)
  unfold program at pl
  obtain ⟨u,go,save,cols,change,free⟩ := start fits input.live (Compile.placed_left pl)
  have first : Local H s u (budget 8 w).time :=
    ⟨⟨8,Nat.le_mul_of_pos_left _ (by omega),go.run_eq⟩,go.paid,go.live⟩
  have site := Compile.placed_right pl
  rw [show (ScheduleRAM.code (block enter) s.pc).length = 8 from rfl,← go.next] at site
  have preserve (j : ℕ) (hj : 218 ≤ j) : u.mem j = s.mem j := go.frame j (by simp [before];omega)
  have hl := input.layout
  have lo := hl.changeHigh
  have ht := hl.transformation
  have space := input.room
  have old := input.old
  have high : 258 ≤ f := by omega
  have oldCap : a.change+n*n ≤ f := by omega
  have raw : RawCache.Input a.cols a.change f (Twice.inputDen A t)
      (current A t x n) (GramScale.rhs A t) u.mem := by
    refine ⟨⟨cols.trans input.head.cols,change.trans input.head.change,free.trans input.p,
      (preserve 240 (by decide)).trans input.head.rank,(preserve 241 (by decide)).trans input.head.rows,
      (preserve 243 (by decide)).trans input.head.den⟩,
      ⟨hl.colsHigh,by rw [Nat.succ_mul];exact hl.matrix,oldCap⟩,?_,?_⟩
    · exact FlagBank.packed input.packed hl.colsHigh hl.matrix (fun j l _ => preserve j (by omega))
    · exact fun j hj => (preserve _ (by omega)).trans (input.clean j hj)
  have rep := GramRebase.at_stage t x full n
  have ind := rep.independent (Greedy.replay_represents A x full n).independent
  have small := (GramRebase.stage_small t x full n).widen (UpdateRows.width_le L).2
  have den := (CacheRAM.wire_den A t).2.trans
    ((InputBounds.length_le_W _).trans ((UpdateRows.width_le L).1.trans (UpdateRows.width_le L).2))
  obtain ⟨v,call⟩ := RawCache.placed raw ind small rep.pos den go.live (Compile.placed_left site)
  have hm : m ≤ L := (InputBounds.input full t).rows
  have pc : u.pc.size ≤ u.pc := Setup.size_self _
  have bill : RawCache.clockBound m n (rawWidth L) f.size u.pc.size ≤
      RawCache.clockBound L n (rawWidth L) C u.pc := by
    simp only [RawCache.clockBound,RawCache.tickBound,RawCache.priceBound,RawCache.wordBound,
      RawCache.addressBound,GramActual.field]
    gcongr
  have ticks : RawCache.ticks m n ≤ RawCache.tickBound L n := by
    apply (RawCache.ticks_le m n).trans; unfold RawCache.tickBound; gcongr
  have mid : Local H u v (Update.cacheFee u.pc n L C) :=
    ⟨⟨_,ticks.trans (Nat.le_add_right ..),call.deterministic⟩,
      call.clock.trans (Nat.add_le_add_left (bill.trans (Nat.le_add_left ..)) _),call.live⟩
  have hold (i : ℕ) (lo : 113 ≤ i) (hi : i ≤ 116) : v.mem i = u.mem i :=
    call.frame _ (by rw [RawCache.mem_writes]; omega)
  have saved : Saved s.mem v.mem :=
    ⟨(hold 113 le_rfl (by decide)).trans save.e,(hold 114 (by decide) (by decide)).trans save.o,
     (hold 115 (by decide) (by decide)).trans save.h,(hold 116 (by decide) le_rfl).trans save.a⟩
  have out := call.result
  have hRank : v.mem 240 = s.mem 240 := (out.header _ le_rfl (by decide)
    (by decide) (by decide) (by decide)).trans (preserve _ (by decide))
  have top : (dest f m n).size ≤ limit c n L := (RawCache.dest_bits ..).trans (by
    change f.size + m + 2*n + 5 ≤ C+L+2*n+5; gcongr)
  have endFits := top.trans (show limit c n L ≤ w by unfold limit w width;omega)
  have nextFits : FitsOut w v.mem := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · rw [hRank]; exact bounded 240 (by unfold tracked;decide)
    · rw [out.cache]; exact (Nat.size_le_size (Nat.le_add_right ..)).trans endFits
    · rw [out.dest]; exact endFits
    · rw [saved.e]; exact fits.e
    · rw [saved.o]; exact fits.o
    · rw [saved.h]; exact fits.h
    · rw [saved.a]; exact fits.a
  have ret := Compile.placed_right site
  rw [RawCache.program_length,← call.next] at ret
  obtain ⟨z,last,rank,pointer,used,scale,output,ht',back⟩ := stop nextFits saved call.live ret
  have done : Local H v z (budget 8 w).time :=
    ⟨⟨8,Nat.le_mul_of_pos_left _ (by omega),last.run_eq⟩,last.paid,last.live⟩
  rw [go.next] at mid
  have all := (first.join mid).join done
  have keep (j : ℕ) (hj : 258 ≤ j) : z.mem j = v.mem j := last.frame j (by simp [after];omega)
  refine ⟨z,f,all,by rw [last.next,call.next,go.next],⟨a,input⟩,last.live,all.well input.well,
    fun j hj hi => (keep _ hj).trans ((out.high _ (by omega) hi).trans (preserve j (by omega))),
    ?_,rank.trans (hRank.trans input.head.rank),pointer.trans out.cache,?_,
    used.trans out.dest,?_,top⟩
  · intro i hi
    by_cases special : i = 220 ∨ i = 224 ∨ i = 231 ∨ i = 244 ∨ i = 245 ∨ i = 246
    · rcases special with rfl|rfl|rfl|rfl|rfl|rfl
      · exact scale
      · exact output
      · exact ht'
      · exact (last.frame _ (by decide)).trans (out.cols.trans input.head.cols.symm)
      · exact (last.frame _ (by decide)).trans (out.change.trans input.head.change.symm)
      · exact back
    unfold tracked at hi
    exact (last.frame _ (by simp [after];omega)).trans
      ((call.frame _ (by rw [RawCache.mem_writes];omega)).trans (go.frame _ (by simp [before];omega)))
  · exact TinyFront.materialized_keep (by unfold base;omega) out.materialized
      (fun i h => last.frame i (by simp [after];omega))
  · intro i hi
    have : f ≤ dest f m n := by unfold dest base; omega
    exact (keep _ (by omega)).trans (out.clean i hi)

#print axioms current_fits
#print axioms execute
end CVPRelease.AfterStream
