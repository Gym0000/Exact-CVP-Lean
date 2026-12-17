import ExactCVP.ReleaseRootDigitsReadback

/-!
# The installed original and auxiliary callers

These are consequences of the existing executions. The original call starts
before table preparation. The auxiliary call instantiates the physical
clock with an a priori width, including the supplied child's magnitude once.
-/

namespace CVPRelease.RootDigits

open LinftySVP.Algorithm (Program State run bits)
open LinftySVP.Algorithm.Structured (At)
open Spec (Basis Coeff)
open FlagImage (Stage)
open ForestLoop (Batch Ready Kernel)

variable {m l W V Y : ℕ} {Q : ℚ} {P : Program} {s : State}

section Original

open GramCore (Data Column)
open GramRebase (cache Represents)
open LayerTables (Context cut plan ports reposition prefixFee Handoff)

variable {x : ForestArgs.Args} {p : PickScan.Fraction} {G g ch : ℕ}
    {X : Data m (15*x.d+x.tail)} {y : Column m} {D : ℤ}
    {A : Basis m (15*x.d+x.tail)} {t : Fin m → ℚ} {xs : ForestSwitch.Children x A Q}

/-- Start with the raw child descriptor, without assuming precomputed
weights or preselected keys. The returned table is bounded at its actual
post-preparation base. -/
theorem original (h : Context x p G xs.length m (cut x A Q))
    (entry : LayerScale.Feed x X y D g ch (cut x A Q) xs p s)
    (addr : s.mem 184 = (G:ℤ)) (cells : CacheRAM.Materialized G (cache D X y) s.mem)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (canonical : cache D X y = LevelReuse.prepare A t)
    (pos : 0 < Q) (eq : (p.num:ℚ)/p.den = Q)
    (idx : x.i = (Projector.step A Q x.n).index)
    (ha : ∀ u j, Spine.Fits W (A u j)) (ht : ∀ u, Spine.Fits W (t u))
    (hv : Spine.Fits V Q) (hy : Rows Y xs)
    (site : Guest.Placed P s.pc (LayerTables.original s.pc)) :
    let k := cut x A Q
    let a := plan x p G xs.length m k h
    let b := ports x p G xs.length m k h
    let arg := reposition x a.next
    let fee := prefixFee x p X y D g ch k G xs h s.pc +
      ForestSwitch.price arg A t Q xs true b P.length (s.pc+760)
    let law := Forest.forest A t Q RecPlan.fair x.n x.a x.reps xs
    let B := Y + increment m (15*x.d+x.tail) x.n W V (Forest.depth A Q x.n+1)
    ∃ μ, Stage P s fee law
        (fun rows u => u.pc = s.pc+4078 ∧
          ∃ z, Handoff x X y D k G xs p Q h s z ∧
            Ready (Batch.fromArgs arg) z.mem (ForestSwitch.step arg A t Q xs) 0 rows u) μ ∧
      μ.map (fun e => AppendRoots.readback (15*x.d+x.tail) e.state.mem) = law ∧
      ∀ e ∈ μ.support, e.state ∈ (run P e.ticks s).support ∧ e.ticks ≤ fee ∧
        e.state.time ≤ s.time+fee ∧ AppendRoots.readback (15*x.d+x.tail) e.state.mem = e.value ∧
        Resident (15*x.d+x.tail) B e.state.mem ∧
        ∀ i : Fin e.value.length, ∀ j : Fin (15*x.d+x.tail),
          bits (e.state.mem (a.next + i.val*(15*x.d+x.tail) + j.val)) + 1 ≤ B+1 := by
  intro k a b arg fee law B
  obtain ⟨μ, stage, eqLaw⟩ := LayerTables.build h entry addr cells rep full canonical pos eq idx site
  refine ⟨μ, stage, eqLaw, ?_⟩
  intro e he
  obtain ⟨⟨_, z, _, ready⟩, time⟩ := stage.post e he
  have words := (readback full ha ht pos hv entry.valid.1 hy eqLaw he).2
  have read : AppendRoots.readback (15*x.d+x.tail) e.state.mem = e.value := ready.control.read
  have rows := words.rows
  rw [read] at rows
  refine ⟨stage.segment.physical e he, stage.segment.bounded e he, time, read, words, ?_⟩
  intro i j
  have cell : e.state.mem (a.next + i.val*(15*x.d+x.tail) + j.val) = e.value.get i j :=
    ready.control.table i j
  rw [cell]
  exact rows.signed _ (List.get_mem _ i) j

end Original

section Auxiliary

open AuxFinish (Problem reader fullProgram fullClock batch confidence commonWidth Complete Published)

variable {D : Problem m l} {xs : Child D.A Q D.c.n₀} {F step unit : ℕ} {body : Kernel}

/-- The data-only reader agrees definitionally with the reader packaged
with the score bank and its representation proof. -/
theorem aux_reader_eq (D : Problem m l) (Q : ℚ) (xs : Child D.A Q D.c.n₀) :
    reader D Q xs = RecursiveWidth.mark D.c.n₀ D.A D.t Q xs := rfl

/-- The maximum over the exact finite sample space obeys the numerical
bound as well. The clock below can use the polynomial directly. -/
theorem sampleWidth_le (full : LinearIndependent ℚ D.A.col)
    (ha : ∀ u j, Spine.Fits W (D.A u j)) (ht : ∀ u, Spine.Fits W (D.t u))
    (pos : 0 < Q) (hv : Spine.Fits V Q) (hn : 0 < D.c.n₀) (hy : Rows Y xs) :
    AuxFinish.sampleWidth (reader D Q xs).sample ≤ Y + budget m l D.c.n₀ W V := by
  apply Finset.sup_le
  intro seed _
  exact Finset.sup_le fun j _ => (aux_mark full ha ht pos hv hn hy seed).size j

/-- Use the installed auxiliary caller with its own tree obligation.
The actual scoring scale is D.qSq, while Q drives the reader. Both the
published selected array and the original raw cells are bounded at once. -/
theorem aux_execute (full : LinearIndependent ℚ D.A.col)
    (ha : ∀ u j, Spine.Fits W (D.A u j)) (ht : ∀ u, Spine.Fits W (D.t u))
    (pos : 0 < Q) (hv : Spine.Fits V Q) (hn : 0 < D.c.n₀) (hy : Rows Y xs)
    (entry : AuxFinish.Input D F (Projector.step D.A Q D.c.n₀).index s.mem)
    (live : s.halted = false)
    (tail : Guest.Clean (ForestArgs.emitArgs D.c.n₀ l
      (Projector.step D.A Q D.c.n₀).index (F+8)).frontier s.mem)
    (site : At P s.pc (fullProgram body s.pc))
    (single : AuxFinish.Tree P body D F (Projector.step D.A Q D.c.n₀).index step unit
      (reader D Q xs).sample s) :
    let i := (Projector.step D.A Q D.c.n₀).index
    let t := batch D.c.n₀ l i F
    let sample := (reader D Q xs).sample
    let B := Y + budget m l D.c.n₀ W V
    let fee := fullClock body t F s.pc m i D.c.n₀ (D.width []) B step unit
    let law := RecPlan.emit RecPlan.fair D.A D.t Q D.qSq D.c.n₀ (confidence D.c.n₀) xs
    ∃ ν, Complete P body t D F i step unit B sample s ν ∧
      Stage P s fee law
        (Published D s.mem F t.start (t.last step) (s.pc+(fullProgram body s.pc).length)) ν ∧
      ν.map (fun e => TrimRAM.readRows l e.state.mem) = law ∧
      ∀ e ∈ ν.support,
        let raw := AppendRoots.readback l e.state.mem
        let out := TrimRAM.readRows l e.state.mem
        Resident l B e.state.mem ∧ out.Sublist raw ∧ Rows B out ∧
          D.width raw ≤ commonWidth D B ∧ D.width out ≤ commonWidth D B := by
  intro i t sample B fee law
  have hs : ∀ seed, Edge.Fits B (sample seed) :=
    fun seed => (aux_mark full ha ht pos hv hn hy seed).size
  obtain ⟨ν, done⟩ := AuxFinish.release entry hn live tail hs site single
  refine ⟨ν, done, ?_,
    done.selected.trans (AuxFinish.emit_law D F Q xs), ?_⟩
  · unfold law
    rw [← AuxFinish.emit_law D F Q xs]
    exact done.stage
  intro e he raw out
  have h := (done.stage.post e he).1
  have sub : out.Sublist raw := by
    unfold out
    rw [h.read]
    exact h.selection.2.1
  have roots : Rows B raw := done.roots_fit e he
  have rows := roots.sublist sub
  exact ⟨resident roots, sub, rows, roots.data D, rows.data D⟩

end Auxiliary

#print axioms LayerTables.original
#print axioms RecursiveWidth.mark
#print axioms AuxReader.erase
-- The imported score bank bundles a representation proof. The executable
-- mark above takes its data fields directly, as shown by aux_reader_eq.
#print axioms AuxFinish.Problem
#print axioms AuxFinish.Problem.A
#print axioms AuxFinish.reader
#print axioms AuxFinish.fullProgram
#print axioms AuxFinish.fullClock
#print axioms original
#print axioms aux_reader_eq
#print axioms sampleWidth_le
#print axioms aux_execute

end CVPRelease.RootDigits
