import ExactCVP.ReleaseBasisGridTrace

/-! # Physical breakpoints in the same host execution -/

namespace CVPRelease.BasisGrid

open LinftySVP.Algorithm (Memory State Program bits addressBits run)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open Spec (Basis)
open CVP.Parameters (Schedule)
open Edge (ExactRun)
open scoped RSA.Machine.Primitives

variable {a : Bases} {c : Schedule} {L m n w g : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {A : Basis m n} {t : Fin m → ℚ}
    {s u v : Memory} {W : Window}

open LinftySVP.Algorithm (run_add)

variable {P : Program} {pc j k : ℕ} {x z : State} {log : Edge.Log}

theorem embedded (before after : Program) :
    At (before ++ program before.length ++ after) before.length (program before.length) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- Offsets count the register adapters as well as the library fragments. -/
theorem sites (here : At P pc (program pc)) :
    At P pc (GramRAM.code rowText pc) ∧
    At P (pc+136) (GramRAM.code BatchSetup.prepare (pc+136)) ∧
    At P (pc+169) (QueryRAM.code (pc+169)) ∧
    At P (pc+238) (GramRAM.code (block handoffOps) (pc+238)) ∧
    At P (pc+239) (GridRAM.residentCode (pc+239)) ∧
    At P (pc+343) (GramRAM.code (block publishOps) (pc+343)) := by
  change At P pc (fragment ctl (lowered (.seq
    (.seq rowText (.seq BatchSetup.prepare QueryRAM.queryText))
    (.seq (block handoffOps) (.seq GridRAM.residentText (block publishOps))))) pc) at here
  exact ⟨here.first.first, here.first.second.first, here.first.second.second,
    here.second.first, here.second.second.first, here.second.second.second⟩

theorem library_sites (here : At P pc (program pc)) :
    At P (pc+2) (ProjectRows.program (pc+2)) ∧
    At P (pc+143) (GramRAM.code ShortestRAM.unitsText (pc+143)) ∧
    At P (pc+169) (QueryRAM.code (pc+169)) ∧
    At P (pc+239) (GridRAM.residentCode (pc+239)) ∧
    At P (pc+247) (GridRAM.code (pc+247)) := by
  obtain ⟨row, prep, query, _, grid, _⟩ := sites here
  change At P pc (fragment ctl (lowered (.seq (block saveOps)
    (.seq ProjectRows.projectText (block restoreOps)))) pc) at row
  change At P (pc+136) (fragment ctl (lowered (.seq
    (.seq (block BatchSetup.beginOps) ShortestRAM.unitsText) (block BatchSetup.linkOps)))
    (pc+136)) at prep
  change At P (pc+239) (fragment ctl (lowered (.seq (block GridRAM.descriptorOps)
    GridRAM.text)) (pc+239)) at grid
  exact ⟨row.second.first, prep.first.second, query, grid, grid.second⟩

/-- Live caller states at each interface, with the exact individual laws.
The observed transfers belong to the resident execution starting at b. -/
structure Calls (P : Program) (x z : State) (c : Schedule) (L : ℕ) (a : Bases)
    (X : Data m n) (y : Column m) (D : ℤ) (A : Basis m n) (w : ℕ)
    (r p u b d : State) (j : ℕ) (log : Edge.Log) : Prop where
  memory : Trace c L a X y D A w x.mem r.mem p.mem u.mem b.mem d.mem z.mem j log
  rows : run P (rowTicks m n) x = PMF.pure r
  rowsPC : r.pc = x.pc+136 ∧ r.halted = false
  units : run P (BatchSetup.prepareTicks n) r = PMF.pure p
  queryPC : p.pc = x.pc+169 ∧ p.halted = false ∧ At P p.pc (QueryRAM.code p.pc)
  query : run P j p = PMF.pure u
  fieldsPC : u.pc = x.pc+238 ∧ u.halted = false
  handoff : run P 1 u = PMF.pure b
  gridPC : b.pc = x.pc+239 ∧ b.halted = false ∧ At P b.pc (GridRAM.residentCode b.pc)
  grid : run P log.length b = PMF.pure d
  accesses : Chunks.Follows P b log
  returnPC : d.pc = x.pc+343 ∧ d.halted = false
  publish : run P 4 d = PMF.pure z

theorem Trace.calls {r p u b d : Memory}
    (h : Trace c L a X y D A w x.mem r p u b d z.mem j log)
    (live : x.halted = false) (here : At P x.pc (program x.pc))
    (law : run P (duration m n j log.length) x = PMF.pure z) :
    ∃ r p u b d, Calls P x z c L a X y D A w r p u b d j log := by
  obtain ⟨rowAt, prepAt, queryAt, ptrAt, residentAt, _⟩ := sites here
  obtain ⟨r', mr, row⟩ := BatchSetup.passage h.transpose.steps live
  subst r
  have pc₁ : r'.pc = x.pc+136 := row.pc
  rw [← pc₁] at prepAt
  obtain ⟨p', mp, prep⟩ := BatchSetup.passage h.prepare.steps row.live
  subst p
  have pc₂ : p'.pc = x.pc+169 := by rw [prep.pc, pc₁]; rfl
  rw [← pc₂] at queryAt
  obtain ⟨u', mu, query⟩ := BatchSetup.passage h.normalize.steps prep.live
  subst u
  have pc₃ : u'.pc = x.pc+238 := by rw [query.pc, pc₂]; rfl
  rw [← pc₃] at ptrAt
  obtain ⟨b', mb, ptr⟩ := BatchSetup.passage h.generate.handoff.steps query.live
  subst b
  have pc₄ : b'.pc = x.pc+239 := by rw [ptr.pc, pc₃]; rfl
  rw [← pc₄] at residentAt
  obtain ⟨d', md, grid⟩ := BatchSetup.passage h.generate.resident.steps ptr.live
  subst d
  have pc₅ : d'.pc = x.pc+343 := by rw [grid.pc, pc₄]; rfl
  have call₁ := row.law P rowAt
  have call₂ := prep.law P prepAt
  have call₃ := query.law P queryAt
  have call₄ := ptr.law P ptrAt
  have call₅ := grid.law P residentAt
  have front : run P (rowTicks m n + (BatchSetup.prepareTicks n + j)) x = PMF.pure u' := by
    rw [run_add, call₁, PMF.pure_bind, run_add, call₂, PMF.pure_bind, call₃]
  rw [duration, run_add, front, PMF.pure_bind, run_add, call₄, PMF.pure_bind,
    run_add, call₅, PMF.pure_bind] at law
  exact ⟨r', p', u', b', d', h, call₁, ⟨pc₁,row.live⟩, call₂, ⟨pc₂,prep.live,queryAt⟩,
    call₃, ⟨pc₃,query.live⟩, call₄, ⟨pc₄,ptr.live,residentAt⟩, call₅,
    h.generate.observed P b' rfl ptr.live residentAt, ⟨pc₅,grid.live⟩, law⟩

#print axioms embedded
#print axioms sites
#print axioms library_sites
#print axioms Trace.calls

end CVPRelease.BasisGrid
