import ExactCVP.ReleaseVacantRateOriginal

/-! # Physical certificates at a visit and at enclosing caller instructions -/

namespace CVPRelease.VacantRate
open ForestArgs (Args)
open ForestLoop (Batch Ready AtPC cursor skip)
open VacantForest (reserve)
open LinftySVP.Algorithm (Memory Program State run)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagImage (Stage)
open SmallDispatch (branchFee)

variable {x : Args} {b pc left target dest : ℕ} {P : Program} {s : State} {m : Memory}

/-- A placed site automatically pays for the starting PC through the host width. -/
theorem placement (site : Guest.Placed P pc (VacantForest.code pc)) :
    pc+1281 ≤ P.length ∧ pc.size ≤ P.length.size := by
  have within : 1280 < (VacantForest.code pc).length := by rw [VacantForest.length]; decide
  have fit : pc+1281 ≤ P.length := by
    by_contra! h
    have eq := site 1280 within
    rw [List.getElem?_eq_none (by omega)] at eq
    exact (Nat.not_le.mpr within) (List.getElem?_eq_none_iff.mp eq.symm)
  exact ⟨fit, Nat.size_le_size (by omega)⟩

/-- Uniform charge for every real visit. Keep the random prefix, actual
per-label suffix, exact instruction charges and the library write sets. -/
theorem visit_trace (h : Sizes x P.length s.pc b) {xs : Rows x}
    (ready : Ready (Batch.fromArgs x) m (reserve (Batch.fromArgs x)) (left+1) xs s)
    (zero : m 150 = 0) (site : Guest.Placed P s.pc (EmptyTree.code s.pc)) :
    let t := Batch.fromArgs x
    let a := VacantForest.args t (cursor s) xs.length (left+1)
    let price := (x.arrivals+x.cap+1)*treeUnit b
    ∃ v out final copied ret delay,
      EmptyTree.Physical P s a xs v out final copied ret delay ∧
      PrefixIn EmptyTree.program s.mem a.fixed a.fixedWrites ∧
      WritePrefix P s a.fixed a.fixedWrites ∧
      Stage P s price a.law (EmptyTree.Returned a xs s)
        (EmptyTree.exits a ret (EmptyTree.duration a delay)) ∧
      ∀ y : a.Label, let k := EmptyTree.duration a delay y
        Runs (a.suffixWindow y) EmptyTree.suffix (out y).mem k (a.suffixWrites y)
          (fun u => u = (ret y).mem ∧ EmptyTree.Input (a.advance y) u ∧
            EmptyTree.Data a y u ∧ AppendRoots.Controller a.base (a.left-1) (List.append xs (a.roots y)) u) ∧
        PrefixIn EmptyTree.suffix (out y).mem k (a.suffixWrites y) ∧
        SameOutside (a.suffixWrites y) (out y).mem (ret y).mem ∧
        RouteKeysRAM.Paid P s (ret y) (a.fixed+k) ∧
        a.fixed+k ≤ price ∧ (ret y).time ≤ s.time+price ∧
        Ready t m (reserve t) left (List.append xs (a.roots y)) (ret y) ∧
        cursor (ret y) ≤ x.f + Capacity b := by
  intro t a price
  obtain ⟨input,room⟩ := VacantForest.raw ready zero
  obtain ⟨v,out,final,copied,ret,delay,r⟩ := EmptyTree.placed input room ready.live site
  have le : a.charge P.length s.pc ≤ price :=
    (VacantForest.charge ready P.length s.pc).trans
      (bound_le h.toBounds h.host (h.start.trans (by unfold scale; omega)))
  refine ⟨v,out,final,copied,ret,delay,r,EmptyTree.program_prefix input,r.written,
    SearchFork.weaken r.stage le,?_⟩
  intro y k
  obtain ⟨lib,pre,frame⟩ := r.suffix_runs y
  have step := ready.advance (VacantForest.more ready (r.returned y))
  exact ⟨lib,pre,frame,(r.charges site y).2.2.2,(r.ticks_le y).trans le,
    (r.time_le y).trans (Nat.add_le_add_left le _),step,step.upper.trans h.toBounds.last_le⟩

/-- Optional caller sites. The initial test falls through on the actual
zero word and the final one jumps on the published positive cursor. -/
theorem wrapped (h : Sizes x P.length s.pc b) (valid : x.Valid) (high : 265 ≤ x.f)
    (input : ForestArgs.Input x s.mem) (tail : Guest.Clean x.frontier s.mem)
    (zero : s.mem 150 = 0) (live : s.halted = false)
    (first : P[s.pc]? = some (.jmpPos 150 target))
    (site : Guest.Placed P (s.pc+1) (VacantForest.code (s.pc+1)))
    (last : P[s.pc+1+1281]? = some (.jmpPos 113 dest))
    (branch : target.size ≤ width b) (ret : dest.size ≤ width b) :
    let t := Batch.fromArgs x
    ∃ μ, Stage P s (factor x*Unit b) (answer x) (AtPC t s.mem (reserve t) dest 0) μ ∧
      μ.map (fun y => AppendRoots.readback t.n y.state.mem) = answer x ∧
      ∀ y ∈ μ.support, cursor y.state ≤ x.f + Capacity b ∧
        y.value.length ≤ x.reps*x.cap ∧ RouteKeysRAM.Paid P s y.state y.ticks := by
  intro t
  obtain ⟨u,test,mem,loc⟩ := SmallDispatch.branch 150 (by decide)
    (val:=0) zero (F:=0) le_rfl live first
  rw [ite_eq_right (by decide)] at loc
  have body : ∃ μ, Stage P u (VacantForest.cost x P.length (s.pc+1)) (answer x)
      (AtPC t s.mem (reserve t) (s.pc+1+1281) 0) μ := by
    rw [← loc, ← mem]
    exact launch valid high (mem.symm ▸ input) (mem.symm ▸ tail)
      (by rw [mem]; exact zero) test.live (by rw [loc]; exact site)
  obtain ⟨μ,path⟩ := body
  have jump := path.next (after:=AtPC t s.mem (reserve t) dest 0) id
    (c:=skip t (reserve t) dest) (fun _ _ post => ForestLoop.jump post last)
  rw [PMF.map_id] at jump
  obtain ⟨ν,finish⟩ := jump
  obtain ⟨ξ,all⟩ := finish.before test
  have le := wrapped_le h branch ret
  rw [Nat.add_assoc] at le
  refine ⟨ξ,SearchFork.weaken all le,?_,?_⟩
  · rw [← all.law, PMF.map, PMF.map]
    exact Flow.bind_on fun y hy => congrArg PMF.pure (all.post y hy).1.2.control.read
  · intro y hy
    have r := (all.post y hy).1.2
    exact ⟨r.upper.trans h.toBounds.last_le,Nat.le_of_add_right_le r.room,
      RouteKeysRAM.paid_of_support (all.segment.physical y hy) r.live⟩

#print axioms EmptyTree.program
#print axioms EmptyTree.suffix
#print axioms placement
#print axioms visit_trace
#print axioms wrapped
end CVPRelease.VacantRate
