import ExactCVP.ReleaseRoundRateReady

/-!
# Recovering persistent data from the table producer

Trace the live movement input through the cache pass, the argument
setup, the two filters and the table writer. This recovers the two
canonical score arrays, scale and change table. The four low scorer
ports are a separate calling convention.
-/
namespace CVPRelease.RoundRate

open LinftySVP.Algorithm (State bits)
open CVP.Parameters (Schedule Cost)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open FlagLayout (Bases)
open InputBounds (W)

variable {m n f : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {c : Schedule} {s y : State} {a : Bases}

/-- The score prologue uses 165 through 168. The table producer
specifies the same four values at 241, 240, 221 and 222. -/
structure ScorePorts (s : State) : Prop where
  rows : s.mem 165 = s.mem 241
  cols : s.mem 166 = s.mem 240
  matrix : s.mem 167 = s.mem 221
  target : s.mem 168 = s.mem 222

structure Retained (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (us : List (Coeff n)) (s : State) (a : Bases) (f : ℕ) (y : State) : Prop where
  input : GridInput.Input c A t x us a f y
  regs : ∀ j, (220 ≤ j ∧ j ≤ 224) ∨ (239 ≤ j ∧ j ≤ 255) → s.mem j = y.mem j
  cells : FlagBank.Before f y.mem s.mem
  below : f ≤ (s.mem 131).toNat
  table : (s.mem 131).toNat ≤ (s.mem 212).toNat

theorem retained (h : TrialTable.Ready c A t x us s) :
    ∃ a f y, Retained c A t x us s a f y := by
  obtain ⟨z,prev,_,cursor,frame,_⟩ := h.previous
  rw [← cursor, h.image.out.base, Int.toNat_natCast] at frame
  have keep := TurnTable.preserved h.image.arrays.frontier frame
  obtain ⟨v,X,setup,ptr,pass⟩ := prev.previous
  obtain ⟨a,f,y,u,inp,cache,args⟩ := setup.previous
  have mid : f ≤ X := by
    have eq := (args.frame 212 (by decide)).trans cache.pointer
    rw [ptr, Int.natCast_inj] at eq
    rw [eq, RawCache.dest, RawCache.base]
    omega
  have first : (s.mem 131).toNat = X := by
    rw [keep.saved 131 (by decide), pass.coldBase, Int.toNat_natCast]
  obtain ⟨xy,yd,df,_⟩ := table_layout h
  have low := mid.trans_eq first.symm
  have toTable := low.trans (xy.trans yd)
  refine ⟨a,f,y,inp,?_,?_,low,xy.trans (yd.trans df)⟩
  · intro j hj
    have bank : 220 ≤ j ∧ j ≤ 255 := by omega
    exact (keep.saved _ (by omega)).trans ((pass.stable _ (.inr (.inl bank))).trans
      ((args.frame _ (by rw [GridArgs.mem_writes]; omega)).trans
        (cache.saved _ (by unfold MoveBank.tracked; omega))))
  · intro j lo lt
    exact (keep.earlier _ (by omega) (lt.trans_le toTable)).trans
      ((pass.stable _ (.inr (.inr (.inl ⟨by omega,lt.trans_le mid⟩)))).trans
        ((args.unchanged _ (by omega)).trans (cache.old _ lo lt)))

namespace Retained
variable (h : Retained c A t x us s a f y)
include h

/-- The saved input already leaves more than seven words above 257.
In particular this argument also covers the zero-dimensional wire. -/
theorem layout :
    265 ≤ a.change ∧ a.change + n*n ≤ a.free ∧ a.free ≤ f := by
  have len : 4 ≤ (cvpBits A t).length := by rw [Wire.cvpBits_length]; omega
  have left := h.input.layout.consumed
  unfold SafeStart.free SafeStart.F₀ SafeStart.a at left
  have right := h.input.layout.matrix
  exact ⟨by omega, h.input.layout.transformation, h.input.old.trans
    ((Nat.le_add_right ..).trans h.input.room)⟩

theorem change :
    TurnWinner.ChangeAt (cvpBits A t).length (s.mem 212).toNat (s.mem 245).toNat
      (replay A x n).change s.mem ∧ 265 ≤ (s.mem 245).toNat := by
  obtain ⟨high,trans,free⟩ := h.layout
  have dst := (h.regs 245 (by decide)).trans h.input.head.change
  have cap := trans.trans free
  rw [dst, Int.toNat_natCast]
  exact ⟨⟨h.input.layout.changeHigh, cap.trans (h.below.trans h.table),
    (h.regs _ (by decide)).trans h.input.head.rank,
    (h.regs _ (by decide)).trans h.input.head.length, dst,
    FlagBank.table h.input.change h.input.layout.changeHigh cap h.cells⟩, high⟩

theorem scale (full : LinearIndependent ℚ A.col) :
    bits (s.mem 220) ≤ W (cvpBits A t).length := by
  have orig := InputBounds.input full t
  rw [h.regs 220 (by decide), h.input.scale]
  exact (CacheRAM.wire_den _ _).2.trans (orig.targets (orig.state x n)).direct.length

theorem score_bounds :
    265 ≤ (y.mem 221).toNat ∧ 265 ≤ (y.mem 222).toNat ∧
    (y.mem 221).toNat + m*n ≤ f ∧ (y.mem 222).toNat + m ≤ f := by
  obtain ⟨high,trans,_⟩ := h.layout
  have room := h.input.room
  have top : a.free ≤ CanonGate.start A x a := by
    rw [CanonGate.start, BasisGrid.frontier_eq]
    exact Nat.le_add_right ..
  rw [h.input.scorePtrs.matrix, h.input.scorePtrs.rhs, Int.toNat_natCast, Int.toNat_natCast]
  unfold CountGate.output CanonRows.nextFree CanonRows.zeros CanonRows.target CanonRows.score at room
  unfold CanonRows.target CanonRows.score
  omega

theorem score (ports : ScorePorts s) : ScoreData (replay A x n).basis t s := by
  have mat := ports.matrix.trans (h.regs 221 (by decide))
  have tgt := ports.target.trans (h.regs 222 (by decide))
  have row := ports.rows.trans ((h.regs 241 (by decide)).trans h.input.head.rows)
  have col := ports.cols.trans ((h.regs 240 (by decide)).trans h.input.head.rank)
  obtain ⟨hi,hj,ex,ev⟩ := h.score_bounds
  have le := h.below.trans h.table
  have X := h.input.matrix
  have v := h.input.target
  simp only [Twice.prepare, Twice.inputDen_eq] at X v
  constructor
  · rw [mat]; exact hi
  · rw [tgt]; exact hj
  · rw [mat]; exact ex.trans le
  · rw [tgt]; exact ev.trans le
  · exact row
  · exact col
  · rw [mat]
    exact FlagBank.table X (by omega) ex h.cells
  · rw [tgt]
    intro i
    exact (h.cells _ (by omega) (by omega)).trans (v i)

end Retained

/-- No rank restriction or a priori bound on the score arrays is needed. -/
theorem stored_of_ports (full : LinearIndependent ℚ A.col)
    (h : TrialTable.Ready c A t x us s) (ports : ScorePorts s) (V : Cost) :
    265 ≤ (s.mem 131).toNat ∧ Stored A t x s V := by
  obtain ⟨a,f,y,tr⟩ := retained h
  obtain ⟨hi,mid,lo⟩ := tr.layout
  have above := lo.trans tr.below
  have sc := tr.scale full
  exact ⟨by omega, tr.score ports, tr.change.1, tr.change.2, sc.trans
    ((show W (cvpBits A t).length ≤ 2 * W (cvpBits A t).length + n by omega).trans
      (le_max_right ..))⟩

end CVPRelease.RoundRate
