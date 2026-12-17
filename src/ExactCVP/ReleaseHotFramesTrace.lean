import ExactCVP.ReleaseHotFramesRead

/-! # The four fixed blocks and the two physical calls on one path -/
namespace CVPRelease.HotFrames

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TurnStack
open Spill (Reg Checked)
open Spec (Coeff)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open scoped RSA.Machine.Primitives

/-- A supported exit with the six contiguous execution intervals. The
first and second guests start at a and b and return at z and t respectively.
Only the four fixed blocks have write-prefix obligations. -/
structure Receipt {n : ℕ} (L R : Slot) (P : Program) (s : State)
    (m F H q w B C : ℕ) (tag : Coeff n) (e : Exit (Pair n))
    (a z u b t : State) (i j : ℕ) : Prop where
  enterLeft : Paid P left.enter H w (left.putWrites F) s a
  leftSite : Guest.Placed P a.pc (L a.pc)
  leftPC : a.pc = s.pc+61
  leftStart : LeftStart m F q tag s.mem a.mem
  leftRun : z ∈ (run P i a).support
  leftReturn : Return L a (F+18) H 8 e.value.1 z
  leaveLeft : Paid P left.leave H w left.takeWrites z u
  between : EndAt left L s F H 8 e.value.1 u
  enterRight : Paid P right.enter H w (right.putWrites (free u.mem)) u b
  rightSite : Guest.Placed P b.pc (R b.pc)
  rightPC : b.pc = HotFrames.rightPC L s.pc
  rightFrame : Start right (free u.mem) u.mem b.mem
  rightStart : RightStart m F (free u.mem) q tag s.mem e.value.1 b.mem
  rightRun : t ∈ (run P j b).support
  rightReturn : Return R b (free u.mem+8) H 0 e.value.2 t
  leaveRight : Paid P right.leave H w right.takeWrites t e.state
  endPC : e.state.pc = exitPC L R s.pc
  result : Output m F (free u.mem) H q tag s.mem e.value.1 e.value.2 e.state.mem
  duration : e.ticks = i+j+185
  budgets : i ≤ B ∧ j ≤ C ∧ z.time ≤ a.time+B ∧ t.time ≤ b.time+C

variable {m n F H q w B C i j : ℕ} {tag : Coeff n} {P : Program} {s a z u b t : State}
    {L R : Slot} {p r : PMF (Rows n)} {ρ : PMF (Exit (Pair n))} {e : Exit (Pair n)}

theorem Execution.receipt (path : Execution L R P s m F H q w B C tag p r ρ)
    (input : Input m F q tag s.mem) (he : e ∈ ρ.support) :
    ∃ a z u b t i j, Receipt L R P s m F H q w B C tag e a z u b t i j := by
  obtain ⟨a, μ, ν, next, l, rights, rfl⟩ := path.paths
  have endPC := (path.stage.post e he).1.pc
  obtain ⟨x, hx, y, hy, rfl⟩ := pairs_support he
  obtain ⟨b, φ, ri⟩ := rights x hx
  obtain ⟨v, hv, vx, tx, lp, _⟩ := l.trace x hx
  obtain ⟨g, hg, gy, ty, rp, _⟩ := ri.trace y hy
  have first := (l.stage.post x hx).1
  have second := (ri.stage.post y hy).1
  obtain ⟨one, time₁⟩ := l.inner.post v hv
  obtain ⟨two, time₂⟩ := ri.inner.post g hg
  have leftEnd : Return L a (F+18) H 8 x.value v.state := vx.symm ▸ one
  have rightEnd : Return R b (free x.state.mem+8) H 0 y.value g.state := gy.symm ▸ two
  refine ⟨a, v.state, x.state, b, g.state, v.ticks, g.ticks, l.pre, l.site, ?_,
    left_start input l.start, l.inner.segment.physical v hv, leftEnd, lp, first, ri.pre,
    ri.site, ?_, ri.start, right_start input first.back ri.start,
    ri.inner.segment.physical g hg, rightEnd, rp, endPC, output input first.back second.back,
    ?_, l.inner.segment.bounded v hv, ri.inner.segment.bounded g hg, time₁, time₂⟩
  · rw [l.pre.next, lengths.1]
  · exact ri.pre.next.trans ((congrArg right.startPC first.pc).trans (pcs L R s.pc).2.2.1)
  · change x.ticks + y.ticks = _
    obtain ⟨i₁,i₂,i₃,i₄⟩ := lengths
    omega

namespace Receipt

variable (h : Receipt L R P s m F H q w B C tag e a z u b t i j)
include h

theorem clock :
    e.state.time = s.time + Clear.blockCharge left.enter s.mem + (z.time-a.time) +
      Clear.blockCharge left.leave z.mem + Clear.blockCharge right.enter u.mem +
      (t.time-b.time) + Clear.blockCharge right.leave t.mem := by
  have := LinkRate.run_time_le h.leftRun
  have := LinkRate.run_time_le h.rightRun
  have := h.enterLeft.clock
  have := h.leaveLeft.clock
  have := h.enterRight.clock
  have := h.leaveRight.clock
  omega

theorem actual :
    e.state.time ≤ s.time + (z.time-a.time) + (t.time-b.time) + cost H w 185 := by
  have el := h.enterLeft.time
  have ll := h.leaveLeft.time
  have er := h.enterRight.time
  have lr := h.leaveRight.time
  obtain ⟨i₁,i₂,i₃,i₄⟩ := lengths
  rw [i₁, cost] at el
  rw [i₂, cost] at ll
  rw [i₃, cost] at er
  rw [i₄, cost] at lr
  unfold cost
  omega

/-- Prefix frames use the real start state of each caller block. There
is no prefix constraint during either LIST execution. -/
theorem prefixes :
    (∀ k ≤ 61, ∀ v ∈ (run P k s).support, SameOutside (left.putWrites F) s.mem v.mem) ∧
    (∀ k ≤ 61, ∀ v ∈ (run P k z).support, SameOutside left.takeWrites z.mem v.mem) ∧
    (∀ k ≤ 32, ∀ v ∈ (run P k u).support,
      SameOutside (right.putWrites (free u.mem)) u.mem v.mem) ∧
    (∀ k ≤ 31, ∀ v ∈ (run P k t).support, SameOutside right.takeWrites t.mem v.mem) := by
  obtain ⟨i₁,i₂,i₃,i₄⟩ := lengths
  exact ⟨fun _ le _ seen => h.enterLeft.prefix_frame (le.trans_eq i₁.symm) seen,
    fun _ le _ seen => h.leaveLeft.prefix_frame (le.trans_eq i₂.symm) seen,
    fun _ le _ seen => h.enterRight.prefix_frame (le.trans_eq i₃.symm) seen,
    fun _ le _ seen => h.leaveRight.prefix_frame (le.trans_eq i₄.symm) seen⟩

/-- In particular, both frame links remain in high memory after the pops.
This uses the actual intermediate frontier, even on an empty draw. -/
theorem links :
    a.mem F = s.mem 257 ∧ u.mem F = s.mem 257 ∧ b.mem F = s.mem 257 ∧
    b.mem (free u.mem) = s.mem 257 ∧ e.state.mem F = s.mem 257 ∧
    e.state.mem (free u.mem) = s.mem 257 := by
  have low := h.leftStart.stock.low
  have room := h.leftStart.stock.room
  have hi : 265 ≤ F := by omega
  have up : F < free u.mem := (left.up F).trans_le h.between.back.array.le
  have pre := h.leftStart.parent
  have one : u.mem F = s.mem 257 :=
    (h.leaveLeft.frame _ (by
      rw [Frame.takeWrites, Finset.mem_union]
      exact not_or.mpr ⟨outside (by omega), pop_high (by omega)⟩)).trans
        ((h.leftReturn.kept.prior F hi (by omega)).trans pre)
  have both := (h.rightFrame.prior F hi up).trans one
  have two := h.rightStart.parent
  have keep (d : ℕ) (lo : 265 ≤ d) (lt : d < free u.mem + 8) : e.state.mem d = b.mem d :=
    (h.leaveRight.frame _ (by
      rw [Frame.takeWrites, Finset.mem_union]
      exact not_or.mpr ⟨outside (by omega), pop_high (by omega)⟩)).trans
        (h.rightReturn.kept.prior d lo lt)
  exact ⟨pre, one, both, two, (keep F hi (by omega)).trans both,
    (keep _ (by omega) (by omega)).trans two⟩

end Receipt

#print axioms Execution.receipt
#print axioms Receipt.clock
#print axioms Receipt.actual
#print axioms Receipt.prefixes
#print axioms Receipt.links

end CVPRelease.HotFrames
