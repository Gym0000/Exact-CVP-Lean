import ExactCVP.ReleaseChartPackDiagonal

/-! # Loop invariant for the shared diagonal -/

namespace CVPRelease.ChartPack

open LinftySVP.Algorithm (Memory bits addressBits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open Edge (ExactRun)

variable {d r c : ℕ} {a : Plan d r c} {C : Cache (15*d+r)} {W : Window}
    {s u : Memory}

structure Diag (a : Plan d r c) (k : ℕ) (s : Memory) : Prop extends Fixed a s where
  index : s 30 = (k : ℤ)
  done : ∀ i : Fin c, k ≤ i.val → s (a.delta+i.val) = a.shape.D (i.castLE a.hk)

theorem mem_diag {i : ℕ} : i ∈ diagArea a ↔
    (20 ≤ i ∧ i ≤ 40) ∨ i = 256 ∨ (a.delta ≤ i ∧ i < a.pairs) := by
  simp only [diagArea,Finset.mem_union,mem_scratch,mem_rg,Plan.pairs,or_assoc]

variable {k : ℕ}

theorem Diag.control (h : Diag a k s) : Diag a k (s.update ctl 1) := by
  have high : 256 < a.delta := a.separate.deltaHigh
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,?_,fun i hi => ?_⟩ <;>
    simp [Finsupp.update_apply,show ctl = 256 from rfl,h.one,h.rows,h.rank,h.cut,
      h.power,h.base,h.index]
  simp [show a.delta+i.val ≠ 256 by omega,h.done i hi]

theorem Diag.step (C : Cache (15*d+r)) (hk : k < c) (h : Diag a (k+1) s) :
    ∃ u, ExactRun (a.window C) diagBody s u 12 (diagArea a) ∧ Diag a k u := by
  obtain ⟨v,step,idx,data⟩ := diag_step C h.toFixed ⟨k,hk⟩ h.index
  have high : 256 < a.delta := a.separate.deltaHigh
  have sub : cell (a.delta+k) ⊆ diagArea a := by
    intro i
    rw [cell,Finset.mem_insert,mem_rg,mem_diag,Plan.pairs]
    omega
  refine ⟨v,step.enlarge sub,h.toFixed.keep (by change 256 < a.delta+k; omega) step.frame,idx,?_⟩
  intro i hi
  rcases hi.eq_or_lt with e | lt
  · obtain rfl : i = ⟨k,hk⟩ := Fin.ext e.symm
    exact data
  · refine (step.frame _ ?_).trans (h.done i lt)
    change a.delta+i.val ∉ cell (a.delta+k)
    rw [cell,Finset.mem_insert,mem_rg]
    omega

/-- The power loop runs once, even at a zero cut. The two signed divisions
in the scan only run at an index below the current rank. -/
theorem diagonal (C : Cache (15*d+r)) (h : Dimensions a s) (ptr : s 202 = (a.delta : ℤ)) :
    ∃ u, ExactRun (a.window C) diagText s u (diagTicks a) (diagArea a) ∧
      ∀ i : Fin c, u (a.delta+i.val) = (a.fields C).delta i := by
  obtain ⟨v,start,res⟩ := power_run C h
  have init : Diag a c v :=
    ⟨⟨res.toCycle,res.value,(start.frame 202 (by decide)).trans ptr⟩,res.count,
      fun i hi => (i.isLt.not_ge hi).elim⟩
  obtain ⟨u,q,out,_⟩ := ExactRun.countdown (r:=r[30]) (b:=diagBody) (I:=Diag a)
    (ticks:=12) (E:=diagArea a) (a.layout C).room (by rw [mem_diag]; exact .inr (.inl rfl))
    (a.layout C).cut (fun _ _ z => z.index) (fun _ _ z => z.control)
    (fun _ _ hk z => z.step C hk) init
  exact ⟨u,(start.enlarge Finset.subset_union_left).seq q,fun i => out.done i (Nat.zero_le _)⟩

theorem diagonal_runs (C : Cache (15*d+r)) (h : Dimensions a s) (ptr : s 202 = (a.delta : ℤ)) :
    Runs (a.window C) diagText s (diagTicks a) (diagArea a)
      (fun u => ∀ M : CVP.BinaryFiber.Maps (15*d) r, WordsAt u a.delta
        (vw fun i : Fin c => Shear.T M a.J (i.castLE a.hk) (i.castLE a.hk))) := by
  obtain ⟨_,run,out⟩ := diagonal C h ptr
  apply run.runs
  intro M
  apply Edge.rowAt_iff_words.mp
  rw [a.fields_eq C M] at out
  exact out

#print axioms diagonal
#print axioms diagonal_runs

end CVPRelease.ChartPack
