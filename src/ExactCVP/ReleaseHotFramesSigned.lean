import ExactCVP.ReleaseHotFramesBoundary

/-! # A concrete two-call run with a signed parent and arbitrary old scratch -/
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

namespace Boundary

def host : Program := [.halt] ++ program (probe true) (probe false) 1 ++ [.halt]

noncomputable def initial (parent junk : ℤ) : State :=
  let m := Finsupp.single 257 parent + Finsupp.single 212 266 + Finsupp.single 218 265 +
    Finsupp.single 265 1 + Finsupp.single 240 1 + Finsupp.single 241 2 +
    Finsupp.single 221 (-19) + Finsupp.single 222 33 + Finsupp.single 158 junk +
    Finsupp.single 225 junk
  ⟨1, m, false, 73, LinftySVP.Algorithm.space m⟩

theorem initial_ok (parent junk : ℤ) :
    Input 2 266 265 (fun _ : Fin 1 => 1) (initial parent junk).mem ∧
    (initial parent junk).mem 257 = parent ∧ (initial parent junk).mem 221 = -19 ∧
    (initial parent junk).mem 222 = 33 := by
  refine ⟨⟨⟨by decide, ?_, ?_⟩, ?_, ?_, ?_, by decide, by decide, ?_⟩, ?_, ?_, ?_⟩
  · simp [initial]
  · intro j hi
    simp [initial, show 257 ≠ j by omega, show 212 ≠ j by omega,
      show 218 ≠ j by omega, show 265 ≠ j by omega, show 240 ≠ j by omega,
      show 241 ≠ j by omega, show 221 ≠ j by omega, show 222 ≠ j by omega,
      show 158 ≠ j by omega, show 225 ≠ j by omega]
  all_goals simp [initial]
  intro j
  simp

/-- At ticks 78 and 187, 212, 225, 158 and 241 are all negative.
The two pops still restore the outer link, signed data and every output. -/
theorem signed (parent junk : ℤ) :
    ∃ z t v, run host 78 (initial parent junk) = PMF.pure z ∧
      run host 187 (initial parent junk) = PMF.pure t ∧
      run host 218 (initial parent junk) = PMF.pure v ∧
      z.mem 212 = -7 ∧ z.mem 225 = -7 ∧ z.mem 158 = -7 ∧ z.mem 241 = -7 ∧
      t.mem 212 = -7 ∧ t.mem 225 = -7 ∧ t.mem 158 = -7 ∧ t.mem 241 = -7 ∧
      v.pc = 219 ∧ v.halted = false ∧ v.mem 257 = parent ∧
      v.mem 241 = 2 ∧ v.mem 240 = 1 ∧ v.mem 221 = -19 ∧ v.mem 222 = 33 ∧
      v.mem 158 = 265 ∧ v.mem 265 = 1 ∧ v.mem 157 = 1 ∧ v.mem 159 = 284 ∧
      v.mem 284 = -7 ∧ v.mem 41 = 0 ∧ v.mem 218 = 293 ∧ v.mem 248 = 293 ∧
      v.mem 212 = 293 ∧ Guest.Clean 293 v.mem := by
  let s := initial parent junk
  obtain ⟨input, link, mat, tgt⟩ := initial_ok parent junk
  have fit := input.fits (H := 293) (by decide) (saved_fits s.mem)
  have here : Guest.Placed host s.pc (program (probe true) (probe false) s.pc) :=
    installed_program _ _ [.halt] [.halt]
  obtain ⟨lh, rh⟩ := split here
  obtain ⟨lp, ls, ll⟩ := Frame.sites lh
  obtain ⟨a, pre, start⟩ := enter_placed (H := 293) left_legal input.entry (by decide) fit
    (s := s) rfl lp
  have apc : a.pc = left.startPC s.pc := pre.next
  rw [← apc] at ls
  obtain ⟨z, first, l, lbad⟩ := probe_placed true (D := 284) (H := 293) (l := 18) (k := 8)
    start.entry start.anchor (by decide) pre.live ls
  have zpc : z.pc = left.stopPC (probe true) s.pc := by
    rw [l.pc, apc]; rfl
  rw [← zpc] at ll
  obtain ⟨u, mid, back, _⟩ := leave_placed left_legal start fit (le_max_right ..)
    l.kept l.array l.live ll
  have upc : u.pc = left.nextPC (probe true) s.pc := by rw [mid.next, zpc]; rfl
  rw [← upc] at rh
  obtain ⟨rp, rs, rl⟩ := Frame.sites rh
  have next := back.fits (by decide) fit (le_max_right ..)
  obtain ⟨b, push, st⟩ := enter_placed right_legal (back.entry input.entry.high)
    back.array.bound next mid.live rp
  have bpc : b.pc = right.startPC u.pc := push.next
  rw [← bpc] at rs
  obtain ⟨t, second, r, rbad⟩ := probe_placed false (D := free u.mem+8) (H := 293)
    (l := 8) (k := 0) st.entry (by rw [Nat.add_sub_cancel]; exact st.anchor)
    (by simpa [list] using back.array.bound) push.live rs
  have tpc : t.pc = right.stopPC (probe false) u.pc := by rw [r.pc, bpc]; rfl
  rw [← tpc] at rl
  obtain ⟨v, post, done, _⟩ := leave_placed right_legal st next (le_max_right ..)
    r.kept r.array r.live rl
  have one : run host 78 s = PMF.pure z := by
    rw [show 78 = 61+17 by decide, LinftySVP.Algorithm.run_add,
      show run host 61 s = PMF.pure a from pre.run_eq, PMF.pure_bind]
    exact first.run_eq
  have two : run host 187 s = PMF.pure t := by
    rw [show 187 = 78+(61+(32+16)) by decide, LinftySVP.Algorithm.run_add, one, PMF.pure_bind,
      LinftySVP.Algorithm.run_add, show run host 61 z = PMF.pure u from mid.run_eq, PMF.pure_bind,
      LinftySVP.Algorithm.run_add, show run host 32 u = PMF.pure b from push.run_eq, PMF.pure_bind]
    exact second.run_eq
  have all : run host 218 s = PMF.pure v := by
    rw [show 218 = 187+31 by decide, LinftySVP.Algorithm.run_add, two, PMF.pure_bind]
    exact post.run_eq
  have out := output input back done
  obtain ⟨_, lo, room, high, cap, endp, _⟩ := out.order
  change leftBase v.mem + 1 ≤ free u.mem at room
  change base v.mem + 0 ≤ free v.mem at cap
  have xl : leftBase v.mem = 284 := by omega
  have yl : base v.mem = 293 := by omega
  have fl : free v.mem = 293 := by omega
  have cell := out.first.data ⟨0, by decide⟩ (0 : Fin 1)
  rw [xl] at cell
  have last : v.mem 248 = 293 := by rw [out.second.frontier, fl]; rfl
  refine ⟨z,t,v,one,two,all,lbad.1,lbad.2.1,lbad.2.2.1,lbad.2.2.2,
    rbad.1,rbad.2.1,rbad.2.2.1,rbad.2.2.2,?_,post.live,out.anchor.trans link,
    out.stock.rows,out.stock.cols,out.stock.matrix.trans mat,out.stock.target.trans tgt,
    out.stock.shift,out.stock.data 0,out.first.count,?_,cell,out.second.count,?_,last,
    out.cursor.trans last,fl ▸ out.clean.clean⟩
  · rw [post.next, tpc, upc]
    change 1 + 61 + (probe true 62).length + 61 + 32 +
      (probe false _).length + 31 = 219
    simp only [probe, TurnStack.length]
    rfl
  · rw [out.first.pointer, xl]; rfl
  · rw [out.second.pointer, yl]; rfl

end Boundary

#print axioms Boundary.host
#print axioms Boundary.signed

end CVPRelease.HotFrames
