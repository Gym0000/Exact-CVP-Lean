import ExactCVP.ReleasePivotFrontLink

/-! # The live sequence of descriptor, completion and block returns -/

namespace CVPRelease.PivotFront

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming State → RamState, Program → Prog, run → ramRun,
  Memory → Mem, bits → ramBits
open LinftySVP.Layered.Main.Impl.ReduceBasis.Completion (Layout Ports magnitude requiredWidth)
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (Stored)
open Pivot (active pivot)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {F src n w : ℕ} {i : Fin n} {z : Fin (n-i.val) → ℤ}
    {P : Prog} {s x y u : RamState} {k j : ℕ}

/-- The two cuts of the original source program, with a certificate for
the same total count at any placement. The scan span uses the end of the
source fragment as its jump limit. -/
structure Source {m : Mem} (h : Entry F src w i z m) (P : Prog) (x y u : RamState)
    (k j : ℕ) : Prop where
  here : At P x.pc (PivotUse.sourceProgram x.pc)
  pc : y.pc = x.pc + (lowered Pivot.Scan.program).size
  live : y.halted = false
  scan : Span (window F (n-i.val) n w) (x.pc + (lowered PivotUse.sourceText).size) P x y k
  bound : k ≤ PivotUse.scanTicks z
  targets : WritePrefix P x k (Pivot.Scan.footprint F (F+(n-i.val)) (active z))
  frame : SameOutside (Pivot.Scan.footprint F (F+(n-i.val)) (active z)) x.mem y.mem
  ports : Ports h.c5 (Pivot.input z) y.mem
  stored : Stored y.mem (F+(n-i.val)) (C5.completion (Pivot.input z))
  decode : Pivot.readPivot (n-i.val) y.mem = pivot z
  writer : PivotUse.Returned (window F (n-i.val) n w) P y u PivotUse.blockText j
    (PivotUse.blockTicks n) (PivotUse.area (dst F (n-i.val)) n n)
    (PivotUse.Materialized h.c5 (dst F (n-i.val)))
  physical : Stored u.mem (dst F (n-i.val)) (FlagStep.block i (Pivot.readPivot (n-i.val) y.mem))
  path : Edge.ExactRun (window F (n-i.val) n w) PivotUse.sourceText x.mem u.mem (k+j)
    (sourceWrites F (n-i.val) n (active z))

/-- The scan is invoked with exactly the descriptors left by the prologue.
Cutting the image at the return PC identifies the two counts with the
composable trace even for callers that jump back into this fragment. -/
theorem source_placed {m : Mem} {h : Entry F src w i z m} (ready : Ready h x.mem)
    (live : x.halted = false) (here : At P x.pc (PivotUse.sourceProgram x.pc)) :
    ∃ y u k j, Source h P x y u k j := by
  let L := x.pc + (lowered PivotUse.sourceText).size
  let Q := P.take L
  obtain ⟨there,link⟩ := Link.restrict (s := x) (t := PivotUse.sourceText) here
  obtain ⟨y,u,k,j,pc,alive,scan,cost,pre,fr,ports,st,read,writer,store,full,_,_⟩ :=
    PivotUse.placed_from_source (x := x) h.block ready.header ready.loaded h.nonzero h.wide
      live there (L := L) le_rfl
  have endPC : u.pc = L := by
    rw [writer.placed.pc,pc,Nat.add_assoc]
    rfl
  have last : Q.length ≤ u.pc := by
    rw [endPC]
    exact List.length_take_le ..
  have path := Link.identify (PivotUse.source_run h.block ready.header ready.loaded
    h.nonzero h.wide) live there full.run writer.placed.live endPC last
  exact ⟨y,u,k,j,here,pc,alive,Link.span scan alive link,cost,
    Link.targets scan.run alive link pre,fr,ports,st,read,Link.extend writer link,store,path⟩

/-- All states and counts belong to the same physical call. -/
structure Placed (h : Entry F src w i z s.mem) (P : Prog) (x y u : RamState)
    (k j : ℕ) : Prop where
  start : s.halted = false
  here : At P s.pc (program s.pc)
  setup : GramRAM.Placed (window F (n-i.val) n w) P s x setupText 7 setupWrites (Ready h)
  source : Source h P x y u k j
  path : Edge.ExactRun (window F (n-i.val) n w) text s.mem u.mem (7+(k+j))
    (writes F (n-i.val) n (active z))
  whole : PivotUse.Returned (window F (n-i.val) n w) P s u text (7+(k+j))
    (ticks n w) (writes F (n-i.val) n (active z)) (Result h)

/-- Arbitrary placement. No initial assumptions on scratch, the program
continuation, the accumulated clock or the peak counter. -/
theorem placed (h : Entry F src w i z s.mem) (live : s.halted = false)
    (here : At P s.pc (program s.pc)) :
    ∃ x y u k j, Placed (s := s) h P x y u k j := by
  change At P s.pc (fragment ctl (.seq (lowered setupText) (lowered PivotUse.sourceText)) s.pc)
    at here
  obtain ⟨setup,ready⟩ := prepare h
  obtain ⟨x,first⟩ := GramRAM.place (post := Ready h) setup ready live here.first
  have next : At P x.pc (PivotUse.sourceProgram x.pc) := by
    rw [first.pc]
    exact here.second
  obtain ⟨y,u,k,j,srcPath⟩ := source_placed (x := x) first.result first.live next
  have setupPath : Edge.ExactRun (window F (n-i.val) n w) setupText s.mem x.mem 7 setupWrites := by
    obtain ⟨v,eq,_,_,charge⟩ := setup.steps s rfl
    have mem : x ∈ (ramRun P 7 s).support := by rw [first.run_eq]; simp
    rw [(charge P live here.first _ le_rfl).run,PMF.mem_support_pure_iff] at mem
    rw [mem,eq]
    exact setup
  have tail := srcPath.path
  have path : Edge.ExactRun (window F (n-i.val) n w) text s.mem u.mem (7+(k+j))
      (writes F (n-i.val) n (active z)) :=
    ⟨setupPath.steps.seq tail.steps,first.frame.union_trans tail.frame,
      prefixIn_seq setupPath.steps setupPath.writes tail.writes⟩
  have bound := (Nat.add_le_add_left (Nat.add_le_add srcPath.bound srcPath.writer.bound) 7).trans
    h.budget
  have post := result first.result first.frame tail.frame srcPath.writer.placed.result
  obtain ⟨v,last⟩ := GramRAM.place (post := Result h) path post live here
  have law : ramRun P (7+(k+j)) s = PMF.pure u := by
    rw [LinftySVP.Algorithm.run_add,first.run_eq,PMF.pure_bind,LinftySVP.Algorithm.run_add,
      srcPath.scan.run,PMF.pure_bind,srcPath.writer.actual]
  have hv : v ∈ (ramRun P (7+(k+j)) s).support := by rw [last.run_eq]; simp
  rw [law,PMF.mem_support_pure_iff] at hv
  subst v
  exact ⟨x,y,u,k,j,live,here,first,srcPath,path,Link.returned last path.writes bound⟩

#print axioms source_placed
#print axioms placed

end CVPRelease.PivotFront
