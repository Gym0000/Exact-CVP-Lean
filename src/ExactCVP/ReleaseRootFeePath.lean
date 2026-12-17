import ExactCVP.ReleaseRootFeeGrid

/-! # Retaining the physical list execution inside both RootReturn contracts -/
namespace CVPRelease.RootFee

open LinftySVP.Algorithm (State Program run)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs writePrefix_mono writePrefix_append)
open RootReturn (Data Back Hot Cold Prepared)
open Spec (Coeff)

variable {s u l e z : State} {P : Program} {m n k H B F : ℕ}
    {D : Data m n} {raw : List (Coeff n)}

/-- The bank needed by the physical picker survives the detailed
FuelRate execution, including the last clean-up phase. -/
theorem bank {c : FuelRate.Call} (r : FuelRate.Placed c P u l k) :
    DirectPick.Original c.plan u.mem l.mem := by
  refine ⟨?_,(r.during _ le_rfl _ r.member).2.2.2.2.2.2 _ (by decide)
    (.inl r.ready.bounds.high),r.before⟩
  obtain ⟨v,y,_,_,path,_⟩ := r.stages
  obtain ⟨a,b,_,_,f,_,_,p,_⟩ := path.last.stages
  apply DirectPick.Bank.trans _ (DirectPick.clean_bank p.clean le_rfl p.clean.supported)
  have fixed := p.pass.retained le_rfl p.pass.supported
  have high := p.entry.bounds.high
  have order := c.tail.p.order c.tail.m c.tail.n c.tail.us.length c.tail.raw.length
  intro i hi
  unfold DirectPick.Saved at hi
  exact (fixed.bank i (by omega) (by omega)).trans
    ((p.save.frame i (by simp; omega)).trans
    ((p.alloc.frame i (by rw [CorrSpace.mem_writes]; omega)).trans
    ((path.first.install.frame i (by simp [ListFuel.writes]; omega)).trans
      (path.first.compute.paid.frame i (by rw [CorrFuel.mem_writes]; omega)))))

/-- The actual list ticks and the states on both sides of the reload.
The stages field of the placed path retains all Text contracts. -/
structure ListPath (D : Data m n) (H B F : ℕ) (raw : List (Coeff n))
    (P : Program) (s u l : State) (k : ℕ) : Prop where
  hot : Hot D H B F raw P s u l
  placed : FuelRate.Placed (call D B F raw s.pc) P u l k

theorem list_path (back : Back D H B F raw s)
    (pl : Guest.Placed P s.pc (RootReturn.hot s.pc)) :
    ∃ u l k, ListPath D H B F raw P s u l k := by
  unfold RootReturn.hot at pl
  obtain ⟨u,prep⟩ := RootReturn.prepare back (Compile.placed_left pl)
  have last := Compile.placed_right pl
  rw [RootReturn.lengths.2,← prep.paid.next] at last
  let c := call D B F raw s.pc
  obtain ⟨l,k,r,localRun,clean,_⟩ := FuelRate.execute (c := c) prep.start prep.paid.next.symm last
  have act : FlagImage.Local P u l (D.listFee B F raw u.pc) := by
    rw [prep.paid.next]
    exact localRun
  have out : DirectPick.ListExit (D.site B F raw) (D.out raw) l.mem := by
    rw [output_eq D B F raw s.pc]
    rw [r.out.next,Int.toNat_natCast] at clean
    exact ⟨r.out.count,r.out.address,r.out.dense,r.out.rows,r.out.next,clean⟩
  exact ⟨u,l,k,⟨prep,act,r.pc,bank r,out⟩,r⟩

noncomputable def listWrites (c : FuelRate.Call) := RootReturn.loadWrites ∪ FuelRate.footprint c

namespace ListPath

variable (p : ListPath D H B F raw P s u l k)
include p

theorem law : run P (46+k) s = PMF.pure l :=
  (p.hot.adapter.paid.resume _).trans p.placed.law

theorem writes : WritePrefix P s (46+k) (listWrites (call D B F raw s.pc)) :=
  writePrefix_append p.hot.adapter.paid.path.run_eq
    (writePrefix_mono p.hot.adapter.paid.path.writes Finset.subset_union_left)
    (writePrefix_mono p.placed.writes Finset.subset_union_right)

theorem frame : SameOutside (listWrites (call D B F raw s.pc)) s.mem l.mem :=
  p.writes.frame _ le_rfl _ (by rw [p.law]; simp)

/-- The adapter's exact memory transition and the billed intermediate
list trace use the same start state u. -/
theorem reload :
    Runs (RootReturn.window H (D.loadWidth B raw.length F))
      RootReturn.loadText s.mem 46 RootReturn.loadWrites (fun v => v = u.mem) ∧
    PrefixIn RootReturn.loadText s.mem 46 RootReturn.loadWrites ∧
    SameOutside RootReturn.loadWrites s.mem u.mem ∧
    DenomRAM.Billed P u l k ∧
    u.time = s.time + Clear.blockCharge RootReturn.loadOps s.mem ∧
    k ≤ l.time - u.time ∧ l.time - u.time ≤ D.listFee B F raw (s.pc+46) := by
  obtain ⟨lib,pre,fr⟩ := p.hot.adapter.paid.library
  exact ⟨lib,pre,fr,p.placed.bill,p.hot.adapter.paid.path.time,p.placed.price⟩

end ListPath

/-- A physical cold execution retaining the same intermediate list exit. -/
structure PickPath (D : Data m n) (H B F : ℕ) (raw : List (Coeff n))
    (P : Program) (s u l e z : State) (k : ℕ) : Prop where
  cold : Cold D H B F raw P s u l e z
  list : ListPath D H B F raw P s u l k

theorem pick_path (back : Back D H B F raw s)
    (pl : Guest.Placed P s.pc (RootReturn.cold s.pc)) :
    ∃ u l e z k, PickPath D H B F raw P s u l e z k := by
  unfold RootReturn.cold DirectPick.cold at pl
  rw [← List.append_assoc] at pl
  obtain ⟨u,l,k,path⟩ := list_path back (Compile.placed_left pl)
  have h := path.hot
  have more := Compile.placed_right pl
  have len : (RootReturn.reload ++ ListFuel.program (s.pc+46)).length = 836 :=
    RootReturn.hot_length _
  rw [len,← h.pc] at more
  have ready := DirectPick.ready h.adapter.start h.original h.result
  obtain ⟨e,mv,pay,data⟩ := DirectPick.install ready h.listRun.live (Compile.placed_left more)
  have last := Compile.placed_right more
  have entry : e.pc = s.pc+46+795 := by rw [mv.next,h.pc]
  rw [DirectPick.refresh_length,← mv.next,← entry] at last
  obtain ⟨z,pick⟩ := DirectPick.placed data
    (DirectPick.output_fit (D.plan B F) D.A D.t D.us raw D.a D.d D.x D.y D.b D.q)
    pay.live last
  have later : (D.plan B F).free ≤ (D.site B F raw).free := (increments D B F raw).1
  have suffix := pick.localRun
  have atPick : e.pc = u.pc+795 := by rw [entry,h.adapter.paid.next]
  rw [atPick] at suffix
  refine ⟨u,l,e,z,k,⟨h.adapter,⟨h.listRun,h.next,h.original,h.result,later,.inr ⟨rfl,mv⟩,pick⟩,
    ?_,by rw [pick.paid.next,atPick]⟩,path⟩
  exact DirectPick.local_mono ((h.listRun.join pay).join suffix)
    (DirectPick.cold_bound (D.plan B F) D.A D.t D.us raw D.fields D.a D.d D.x D.y D.b D.q u.pc)

#print axioms bank
#print axioms list_path
#print axioms ListPath.writes
#print axioms ListPath.reload
#print axioms pick_path

end CVPRelease.RootFee
