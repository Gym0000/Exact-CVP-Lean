import ExactCVP.ReleaseGramRAMPlaced

/-! # Empty intervals, aliasing, signed rounding and zero stores -/

namespace CVPRelease.GramRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column dot blend project)
open Edge (ExactRun Fits RowAt)
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits, Memory → Mem,
  Program → Prog, State → RamState, run → ramRun

variable {W : Window} {s u : Mem} {p q r m w k : ℕ} {v x y : Column m} {d e l : ℤ}

/-- Empty buffers can coincide at the exclusive upper bound. -/
theorem empty_runs (hp : 257 < p) (endp : p ≤ W.hi)
    {v x y : Column 0} (input : Input p p p d e v x y s)
    (pos : 0 < d) (hd : ramBits d ≤ w) (he : ramBits e ≤ w) (width : 3*w ≤ W.width) :
    Runs W projectText s 11 dotWrites
      (fun u => u 220 = 0 ∧ Kept s u ∧ ∀ a ≥ 258, u a = s a) := by
  have no : Disjoint (rg p 0) (rg p 0) := by simp [rg]
  have lay : Layout W p p p 0 := ⟨⟨hp, hp, endp, endp⟩, hp, endp, no, no⟩
  have fits (z : Column 0) : Fits w z := fun i => Fin.elim0 i
  have incl : projectWrites p 0 ⊆ dotWrites := by simp [projectWrites, rg]
  apply (project_runs lay input pos hd he (fits _) (fits _) (fits _) width).mono incl
    (show projectTicks 0 ≤ 11 by decide)
  intro u fr post
  refine ⟨post.value.trans ?_, post.kept, fun a _ => (fr.mono incl) _ ?_⟩
  · simp [GramCore.dot_eq]
  · rw [mem_dotWrites]
    omega

/-- A dot with one physical column needs only a single region hypothesis. -/
theorem self_dot_runs (hp : 257 < p) (endp : p+m ≤ W.hi)
    (dim : s 210 = (m : ℤ)) (left : s 211 = (p : ℤ)) (right : s 212 = (p : ℤ))
    (data : RowAt s p v) (hv : Fits w v) (width : 2*w ≤ W.width) :
    Runs W dotText s (dotTicks m) dotWrites (DotResult s p p w v v) :=
  dot_runs ⟨hp, hp, endp, endp⟩ ⟨dim, left, right, data, data⟩ hv hv width

theorem zero_dot_runs (lay : DotLayout W p q m)
    (input : DotInput p q (fun _ : Fin m => 0) (fun _ => 0) s) :
    Runs W dotText s (dotTicks m) dotWrites (fun u => u 220 = 0 ∧ Kept s u) := by
  have fits : Fits 0 (fun _ : Fin m => 0) := fun _ => le_rfl
  apply (dot_runs lay input fits fits (by omega)).result
  intro u _ h
  exact ⟨h.value.trans (by simp [GramCore.dot_eq]), h.kept⟩

/-- Only eleven cells are set. In particular, all scratch, control and
output registers retain the caller's arbitrary initial contents. -/
noncomputable def sample (s : Mem) : Mem :=
  let a := ((s.update 210 2).update 211 258).update 212 259
  let b := ((a.update 213 261).update 214 3).update 215 (-2)
  let c := ((b.update 258 (-2)).update 259 1).update 260 3
  (c.update 261 3).update 262 (-1)

def sampleWindow : Window := ⟨258, 263, 6, by decide⟩

theorem sample_layout : Layout sampleWindow 258 259 261 2 := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, ?_, ?_⟩ <;>
    apply Finset.disjoint_left.mpr <;> intro a ha hb <;>
    rw [mem_rg] at ha hb <;> omega

theorem sample_input (s : Mem) : Input 258 259 261 3 (-2) ![-2,1] ![1,3] ![3,-1] (sample s) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals first
    | intro i; fin_cases i <;> simp [sample, Finsupp.update_apply]
    | simp [sample, Finsupp.update_apply]

/-- The second pivot word is also the first original word. The numerator
-4 rounds down to -2 on division by 3, while 1 divided by 3 overwrites
the old -1 by zero. The last written address is exactly hi-1. -/
theorem signed_overlap_runs (s : Mem) :
    Runs sampleWindow projectText (sample s) 57 (projectWrites 261 2)
      (fun u => u 220 = 1 ∧ u 261 = -2 ∧ u 262 = 0 ∧ u 259 = 1 ∧
        u 219 = s 219 ∧ u 263 = s 263) := by
  have hv : Fits 2 (![-2,1] : Column 2) := by intro i; fin_cases i <;> decide
  have hx : Fits 2 (![1,3] : Column 2) := by intro i; fin_cases i <;> decide
  have hy : Fits 2 (![3,-1] : Column 2) := by intro i; fin_cases i <;> decide
  apply (project_runs sample_layout (sample_input s) (by decide) (by decide) (by decide)
    hv hx hy (by decide)).result
  intro u fr post
  refine ⟨post.value.trans ?_, (post.output.ys 0).trans ?_, (post.output.ys 1).trans ?_,
    post.output.vs 1, (post.kept 219 (by decide) le_rfl).trans ?_,
    (fr 263 (by rw [mem_projectWrites]; omega)).trans ?_⟩
  all_goals first | decide | simp [sample, Finsupp.update_apply]

#print axioms signed_overlap_runs

end CVPRelease.GramRAM
