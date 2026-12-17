import ExactCVP.ReleaseAuxFinishLaunch

/-! Public call at the caller's column type, including the actual
RecPlan.emit distribution for the child table supplied to AuxReader. -/

namespace CVPRelease.AuxFinish

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt RowAt)
open Spec (Basis Coeff)
open ForestLoop (Batch cursor)

open CVP CVP.IntegerAveraging
open ForestLoop (Kernel Single)
open Front (Bits)
open CVPRelease.Flow (Exit)
open FlagImage (Stage)

variable {m l B i F step unit W : ℕ} {P : Program} {s : State} {body : Kernel}
  {D : Problem m l} {sample : Bits B → Coeff l}

/-- This dependent transport removes the zero shear dimension. It has
no effect on the installed text, clock or physical sample. -/
def atRank {n : ℕ} (rank : n = l) (sample : Bits B → Coeff l) : Bits B → Coeff n :=
  rank.symm ▸ sample

/-- The physical obligation on the tree in the full program. Its entry is
two instructions after the loop guard, on the very same host. -/
def Tree (P : Program) (body : Kernel) (D : Problem m l) (F i step unit : ℕ)
    (sample : Bits B → Coeff l) (s : State) :=
  let t := batch D.c.n₀ l i F
  Single P t (prepared s.mem) step unit (s.pc+121) body
    (ProjectForest.one t.j (Regime.pad D.c.n₀) (atRank (batch_rank ..) sample))

/-- A certificate for the whole execution as observed by the outer caller.
The raw and selected marginals share the underlying exit distribution. -/
structure Complete (P : Program) (body : Kernel) (t : Batch) (D : Problem m l)
    (F i step unit W : ℕ) (sample : Bits B → Coeff l) (s : State)
    (ν : PMF (Exit (List (Coeff l)))) : Prop where
  stage : Stage P s (fullClock body t F s.pc m i D.c.n₀ (D.width []) W step unit)
    (buildLaw D t.j (Regime.pad D.c.n₀) (confidence D.c.n₀) sample)
    (Published D s.mem F t.start (t.last step) (s.pc+(fullProgram body s.pc).length)) ν
  pair : ν.map (readPair l) = (rawLaw t.j (Regime.pad D.c.n₀) t.count sample).map
    (fun xs => (xs,D.select xs))
  raw : ν.map (fun y => AppendRoots.readback l y.state.mem) = rawLaw t.j (Regime.pad D.c.n₀) t.count sample
  selected : ν.map (fun y => TrimRAM.readRows l y.state.mem) =
    buildLaw D t.j (Regime.pad D.c.n₀) (confidence D.c.n₀) sample
  growth_bound : ∀ y ∈ ν.support, cursor y.state ≤ F + (8+growth t step)
  roots_fit : ∀ y ∈ ν.support, ∀ x ∈ AppendRoots.readback l y.state.mem, ∀ j, (x j).natAbs.size ≤ W

private theorem independent {t : Batch} (rank : t.n = l) (ht : t = batch D.c.n₀ l i F)
    (h : Input D F i s.mem) (pos : 0 < D.c.n₀) (live : s.halted = false)
    (tail : Guest.Clean t.start s.mem) (hs : ∀ seed, Edge.Fits W (sample seed))
    (site : At P s.pc (fullProgram body s.pc))
    (single : Single P t (prepared s.mem) step unit (s.pc+121) body
      (ProjectForest.one t.j (Regime.pad D.c.n₀) (atRank rank sample))) :
    ∃ ν, Complete P body t D F i step unit W sample s ν := by
  subst l
  obtain ⟨a,u,μ,ν,built⟩ := launch ht h pos live tail hs site single
  refine ⟨_,built.stage,?_,?_,?_,?_,?_⟩
  · rw [PMF.map_comp]
    exact built.repeated.joint
  · rw [PMF.map_comp]
    exact built.repeated.raw
  · rw [PMF.map_comp]
    exact built.repeated.selected
  · intro y hy
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,limit⟩ := built.split hy
    exact limit
  · intro y hy
    obtain ⟨x,hx,_,_,_,_,_,_,_,read,_,_⟩ := built.split hy
    rw [read]
    exact (built.repeated.widths x hx).1

/-- Full caller with a supplied sample bound. The initial eight high
words and the whole concatenation reservation need no initialization. -/
theorem release (h : Input D F i s.mem) (pos : 0 < D.c.n₀) (live : s.halted = false)
    (tail : Guest.Clean (ForestArgs.emitArgs D.c.n₀ l i (F+8)).frontier s.mem)
    (hs : ∀ seed, Edge.Fits W (sample seed))
    (site : At P s.pc (fullProgram body s.pc))
    (single : Tree P body D F i step unit sample s) :
    ∃ ν, Complete P body (batch D.c.n₀ l i F) D F i step unit W sample s ν := by
  have start := Batch.start_eq (ForestArgs.emitArgs D.c.n₀ l i (F+8)) (ForestArgs.emit_valid pos)
  exact independent (batch_rank ..) rfl h pos live (start.symm ▸ tail) hs site single

theorem release_auto (h : Input D F i s.mem) (pos : 0 < D.c.n₀) (live : s.halted = false)
    (tail : Guest.Clean (ForestArgs.emitArgs D.c.n₀ l i (F+8)).frontier s.mem)
    (site : At P s.pc (fullProgram body s.pc))
    (single : Tree P body D F i step unit sample s) :
    ∃ ν, Complete P body (batch D.c.n₀ l i F) D F i step unit (sampleWidth sample) sample s ν :=
  release h pos live tail (sample_fit sample) site single

/-- Exact zero-shear mark from the observed child of this level. -/
def reader (D : Problem m l) (v : ℚ)
    (child : List (Coeff (l-(Projector.step D.A v D.c.n₀).cut.val))) : AuxReader.Mark l :=
  let z := Projector.step D.A v D.c.n₀
  AuxReader.erase m l D.A z.cut.val (Nat.le_of_lt_succ z.cut.isLt)
    D.t v D.c.n₀ z.index (24*Regime.logarithm D.c.n₀*z.index-1+1) child

theorem emit_law (D : Problem m l) (F : ℕ) (v : ℚ)
    (child : List (Coeff (l-(Projector.step D.A v D.c.n₀).cut.val))) :
    let i := (Projector.step D.A v D.c.n₀).index
    buildLaw D (batch D.c.n₀ l i F).j (Regime.pad D.c.n₀) (confidence D.c.n₀)
      (reader D v child).sample =
      RecPlan.emit RecPlan.fair D.A D.t v D.qSq D.c.n₀ (confidence D.c.n₀) child := by
  intro i
  rw [RecPlan.emit,PMF.monad_map_eq_map]
  rfl

/-- The current variance v drives the reader. The independent signed
fraction D.qSq drives the one global selection, as in RecPlan.emit. -/
theorem emit (v : ℚ) (child : List (Coeff (l-(Projector.step D.A v D.c.n₀).cut.val)))
    (h : Input D F (Projector.step D.A v D.c.n₀).index s.mem)
    (pos : 0 < D.c.n₀) (live : s.halted = false)
    (tail : Guest.Clean (ForestArgs.emitArgs D.c.n₀ l
      (Projector.step D.A v D.c.n₀).index (F+8)).frontier s.mem)
    (site : At P s.pc (fullProgram body s.pc))
    (single : Tree P body D F (Projector.step D.A v D.c.n₀).index step unit
      (reader D v child).sample s) :
    let i := (Projector.step D.A v D.c.n₀).index
    let t := batch D.c.n₀ l i F
    let sample := (reader D v child).sample
    let W := sampleWidth sample
    let law := RecPlan.emit RecPlan.fair D.A D.t v D.qSq D.c.n₀ (confidence D.c.n₀) child
    ∃ ν, Complete P body t D F i step unit W sample s ν ∧
      Stage P s (fullClock body t F s.pc m i D.c.n₀ (D.width []) W step unit) law
        (Published D s.mem F t.start (t.last step) (s.pc+(fullProgram body s.pc).length)) ν ∧
      ν.map (fun y => TrimRAM.readRows l y.state.mem) = law := by
  obtain ⟨ν,run⟩ := release_auto h pos live tail site single
  exact ⟨ν,run,(emit_law D F v child) ▸ run.stage,run.selected.trans (emit_law D F v child)⟩

#print axioms atRank
#print axioms release
#print axioms release_auto
#print axioms emit_law
#print axioms emit
end CVPRelease.AuxFinish
