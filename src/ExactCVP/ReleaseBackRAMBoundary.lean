import ExactCVP.ReleaseBackRAMClients

/-! # The inactive reverse pass needs no payload or payload-width hypothesis -/

namespace CVPRelease.BackRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun RowAt)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits

variable {W : Window} {s : Mem} {p : Ports} {n : ℕ}

/-- Even at cut zero the entire output is overwritten. The only live
inputs consumed by this execution are n, the destination and the cut. -/
theorem zero_cut_exact (l : Layout W p n) (args : Args p n 0 s) :
    ∃ y, ExactRun W backText s y (6*n+12) (writes p.out n) ∧
      Args p n 0 y ∧ Live p n 0 y ∧ y ctl = 1 ∧ RowAt y p.out (fun _ : Fin n => 0) := by
  have h : Input p 0 (Edge.tableView s p.matrix n n) (targetView s p n) (offsetView s p n) s :=
    ⟨args, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨a, clear, live, zeros, _⟩ := clear_exact l args
  obtain ⟨u, start, left⟩ := start_exact l (Nat.zero_le n) (h.keep l clear.frame).args live
  have off : ¬ 0 < u 26 := by rw [left.count]; simp
  have wide : wordBits (u 26) ≤ (W.env 0).width := by rw [left.count]; exact Nat.zero_le _
  have ctrl : ctl ∈ scratch := by decide
  have exit : ExactRun W (.whilePos 26 rowBody) u (u.update ctl 1) 3 scratch :=
    ⟨Steps.whileDone off l.room wide, (SameOutside.refl _ u).update ctrl 1,
      prefixIn_whileDone off ctrl⟩
  have tail := start.toExactRun.seq exit
  have path := clear.toExactRun.seq (tail.enlarge scratch_sub)
  have ticks : clearTicks n + (1+3) = 6*n+12 := by unfold clearTicks; omega
  rw [ticks] at path
  exact ⟨_, path, (h.keep l path.frame).args, left.control, by simp, row_keep zeros l tail.frame⟩

theorem zero_cut (l : Layout W p n) (args : Args p n 0 s) :
    Runs W backText s (6*n+12) (writes p.out n) (fun y =>
      Args p n 0 y ∧ y 26 = 0 ∧ RowAt y p.out (fun _ : Fin n => 0)) := by
  obtain ⟨_, path, header, live, _, cells⟩ := zero_cut_exact l args
  exact path.runs ⟨header, live.count, cells⟩

theorem empty (l : Layout W p 0) (args : Args p 0 0 s) :
    Runs W backText s 12 (writes p.out 0) (fun y =>
      Args p 0 0 y ∧ y 26 = 0 ∧ y ctl = 1 ∧ SameOutside scratch s y) := by
  obtain ⟨_, path, header, live, ctrl, _⟩ := zero_cut_exact l args
  have sub : writes p.out 0 ⊆ scratch := by
    intro a ha
    rw [mem_writes] at ha
    rw [mem_scratch]
    omega
  exact path.runs ⟨header, live.count, ctrl, path.frame.mono sub⟩

#print axioms zero_cut
#print axioms empty

end CVPRelease.BackRAM
