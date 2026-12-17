import ExactCVP.ReleaseTabAllocateForestBank

/-! An optional end-to-end placement of the existing chronological forest
loop with the fixed caller. The empty-forest case still executes selection. -/

namespace CVPRelease.TabAllocate

open LinftySVP.Algorithm (Memory Program State run addressBits bits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (TableAt RowAt ExactRun)
open TableRows (distinct select score margin)
open TabSelect (Scalars Buffers Represents answer dataWidth digits)

open AppendRoots (cursor)
open AppendRoots.Forest (Tree Layout Ready History Visit roots finish touched envelope)

variable {m l base floor j i : ℕ} {xs : List (Coeff l)} {ts : List (Tree l)}
    {tree : Tree l} {P : Program} {a b z : State}

/-- The value already present at 113 on loop exit. This is an observer
of the producer's trace, never an extra argument to the RAM. -/
noncomputable def forestFree (F : ℕ) (ts : List (Tree l)) :=
  ts.foldl (fun _ t => (PeelRAM.bottom t.source).p) F

theorem visit_free {left : ℕ} (e : Visit P base tree xs left a b j) :
    b.mem 113 = ((PeelRAM.bottom tree.source).p : ℤ) := by
  cases e with
  | mk _ _ _ _ _ linked _ mem =>
    rw [mem, Finsupp.update_apply, ite_eq_right (by decide : (113 : ℕ) ≠ ctl)]
    exact collector_free linked.peel.returned.value linked.collector

theorem forest_free (h : History P base xs ts a b j)
    (empty : ts = [] → a.mem 113 = (floor : ℤ)) :
    b.mem 113 = (forestFree floor ts : ℤ) := by
  induction h generalizing floor with
  | done _ _ mem =>
    rw [mem, Finsupp.update_apply, ite_eq_right (by decide : (113 : ℕ) ≠ ctl)]
    exact empty rfl
  | @more _ _ tree _ _ _ _ _ _ head _ ih =>
    exact ih (floor := (PeelRAM.bottom tree.source).p) (fun _ => visit_free head.visit)

theorem forest_free_ge (layout : Layout floor base xs ts) {F : ℕ} (le : floor ≤ F) :
    floor ≤ forestFree F ts := by
  induction ts generalizing xs F with
  | nil => exact le
  | cons t ts ih =>
    have region := layout.regions t List.mem_cons_self
    exact ih layout.tail (region.starts.trans (PeelRAM.descend_ptr t.source t.source.j))

noncomputable def forestBases (D : Bases) (ts : List (Tree l)) : Bases :=
  { D with free := forestFree D.free ts }

variable {D : Bases} {c : Scalars} {X : IntTable m l} {y : Fin m → ℤ}
    {A : Basis m l} {t : Fin m → ℚ} {qSq : ℚ}

/-- A forest may reuse its workspace after each tree, including at the
last return. Unfilled space preceding the floor is protected throughout. -/
theorem after_forest (layout : Layout D.free D.raw xs ts)
    (e : AppendRoots.Forest.Execution P D.raw xs ts a b i)
    (data : Retained D c X y a.mem)
    (apart : Apart D m l (cursor D.raw xs) (finish D.raw xs ts))
    (empty : ts = [] → a.mem 113 = (D.free : ℤ)) :
    Below (forestBases D ts) m l (xs++roots ts).length ∧
    Input (forestBases D ts) c X y (xs++roots ts) b.mem := by
  have grow := forest_free_ge layout le_rfl
  have bank := forest_bank layout data.rawHigh
  have kept : Retained (forestBases D ts) c X y b.mem := by
    apply data.keep grow (fun q lo up => e.path.frame _ (bank q lo up))
    intro q hq
    have ⟨hi, up⟩ := data.bounds hq
    have sep := apart q hq
    apply e.path.frame
    intro hit
    have := AppendRoots.Forest.high_frame layout hi hit
    omega
  exact ⟨kept.below (layout.bound.trans grow), kept.input e.result (forest_free e.history empty)⟩

/-- The 993-instruction loop hands its actual 117/118 table directly
to the 461-instruction call. For a nonempty forest even the incoming
value in register 113 is unconstrained. -/
theorem forest_placed (layout : Layout D.free D.raw xs ts)
    (ready : Ready D.raw xs ts a.mem)
    (data : Retained D c X y a.mem)
    (apart : Apart D m l (cursor D.raw xs) (finish D.raw xs ts))
    (empty : ts = [] → a.mem 113 = (D.free : ℤ))
    (rep : Represents c X y A t qSq) (live : a.halted = false)
    (code : At P a.pc (forestProgram a.pc)) :
    let all := xs ++ (ts.map Tree.roots).flatten
    let F := forestFree D.free ts
    let U := envelope ts xs.length
    let E := touched D.raw ts xs.length
    ∃ b z i j, AppendRoots.Forest.Execution P D.raw xs ts a b i ∧
      Linked AppendRoots.Forest.loop U E P (forestBases D ts) c X y A t qSq all a b z i j ∧
      b.mem 113 = (F : ℤ) ∧ AppendRoots.readback l b.mem = all ∧
      run P (i+j) a = PMF.pure z ∧ z.pc = a.pc+1454 ∧ z.halted = false ∧
      z.mem 113 = (top F all.length l : ℤ) ∧ z.mem 218 = (output F all.length l : ℤ) ∧
      TrimRAM.readRows l z.mem = select (score A t) (margin c.n₀ qSq) all ∧
      (∀ f ≤ i+j, ∀ v ∈ (run P f a).support, ∀ q, 140 ≤ q → q ≤ 199 → v.mem q = a.mem q) ∧
      z.time ≤ a.time + (AppendRoots.Forest.time ts xs.length a.pc +
        timeBound F (a.pc+993) m l all.length (dataWidth c X y all)) := by
  have site : At P a.pc (AppendRoots.Forest.image a.pc) := code.first
  obtain ⟨b, i, forest⟩ := AppendRoots.Forest.walk layout ready live site
  have ret := forest.returned live site
  obtain ⟨h, input⟩ := after_forest layout forest data apart empty
  obtain ⟨z, j, both⟩ := link h forest.result input rep forest.path forest.run ret.pc live
    ret.live AppendRoots.Forest.clean code
  exact ⟨b, z, i, j, forest, both, input.ports.free, forest.result.read, both.run, both.pc,
    both.select.path.live, both.select.value.free, both.select.value.out, both.select.value.read,
    both.durable h.high (forest_bank layout data.rawHigh), both.time ret.time⟩

#print axioms visit_free
#print axioms forest_free
#print axioms forest_free_ge
#print axioms after_forest
#print axioms forest_placed

end CVPRelease.TabAllocate
