import ExactCVP.ReleaseGramRAMBlend

/-! # Exact signed column projection and composable calls -/

namespace CVPRelease.GramRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column dot blend project)
open Edge (ExactRun Fits RowAt)
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits, Memory → Mem,
  Program → Prog, State → RamState, run → ramRun

variable {W : Window} {s u : Mem} {p q r m w k : ℕ} {v x y : Column m} {d e l : ℤ}

/-- The updated residual is a resident column at the original pointer.
The ABI is reusable and the five other input words are still available. -/
structure Result (s : Mem) (p q r w : ℕ) (d e : ℤ) (v x y : Column m) (u : Mem) : Prop where
  output : Input p q r d e v x (project d e v x y) u
  kept : Kept s u
  value : u 220 = dot v x
  bound : ramBits (u 220) ≤ dotWidth w m
  words : ∀ i : Fin m, ramBits (u (r+i.val)) ≤ projectWidth w m
  counter : Counter u 0
  control : u ctl = 1

/-- This stronger internal version works for every machine divisor. It
also permits a scale obtained by a diagonal call at the same input width. -/
theorem project_exact (lay : Layout W p q r m) (input : Input p q r d e v x y s)
    (hd : ramBits d ≤ w) (he : ramBits e ≤ dotWidth w m)
    (hv : Fits w v) (hx : Fits w x) (hy : Fits w y)
    (width : projectWidth w m ≤ (W.env 0).width) :
    ∃ u, ExactRun W projectText s u (projectTicks m) (projectWrites r m) ∧
      Result s p q r w d e v x y u := by
  obtain ⟨a, first, scalar⟩ := dot_exact lay.toDotLayout input.toDotInput hv hx
    ((dot_le_project w m).trans width)
  obtain ⟨u, second, done, control⟩ := blend_exact lay (input.keep lay first.frame) scalar.value
    hd he (dot_bits hv hx) hv hy width
  have full := (first.enlarge Finset.subset_union_left).seq (second.enlarge (blend_sub r m))
  have output := done.input
  rw [mixed_end] at output
  refine ⟨u, full, output, lay.abi full.frame, done.value,
    done.value.symm ▸ dot_bits hv hx, ?_, done.counter, control⟩
  intro i
  rw [output.ys i]
  exact project_bits d he hv hx hy i

theorem project_runs_wide (lay : Layout W p q r m) (input : Input p q r d e v x y s)
    (hd : ramBits d ≤ w) (he : ramBits e ≤ dotWidth w m)
    (hv : Fits w v) (hx : Fits w x) (hy : Fits w y) (width : 3*w ≤ W.width) :
    Runs W projectText s (projectTicks m) (projectWrites r m) (Result s p q r w d e v x y) := by
  obtain ⟨_, path, post⟩ := project_exact lay input hd he hv hx hy
    (project_fits lay.toDotLayout.dim width)
  exact path.runs post

/-- The common w-bit interface. Positive d is the Gram recurrence domain.
No divisibility of any numerator is assumed. -/
theorem project_runs (lay : Layout W p q r m) (input : Input p q r d e v x y s)
    (_pos : 0 < d) (hd : ramBits d ≤ w) (he : ramBits e ≤ w)
    (hv : Fits w v) (hx : Fits w x) (hy : Fits w y) (width : 3*w ≤ W.width) :
    Runs W projectText s (projectTicks m) (projectWrites r m) (Result s p q r w d e v x y) :=
  project_runs_wide lay input hd (he.trans (word_le_dot w m)) hv hx hy width

/-- The second pass may also be called directly on an already computed dot. -/
theorem blend_runs (lay : Layout W p q r m) (input : Input p q r d e v x y s)
    (value : s 220 = dot v x) (hd : ramBits d ≤ w) (he : ramBits e ≤ dotWidth w m)
    (hv : Fits w v) (hx : Fits w x) (hy : Fits w y) (width : 3*w ≤ W.width) :
    Runs W blendText s (blendTicks m) (blendWrites r m) (Result s p q r w d e v x y) := by
  obtain ⟨u, path, done, control⟩ := blend_exact lay input value hd he (dot_bits hv hx)
    hv hy (project_fits lay.toDotLayout.dim width)
  have out := done.input
  rw [mixed_end] at out
  refine path.runs ⟨out, lay.abi (path.frame.mono (blend_sub r m)), done.value,
    done.value.symm ▸ dot_bits hv hx, ?_, done.counter, control⟩
  intro i
  rw [out.ys i]
  exact project_bits d he hv hx hy i

#print axioms project_exact
#print axioms project_runs
#print axioms blend_runs

end CVPRelease.GramRAM
