import ExactCVP.ReleaseMoveOneBounds

/-! # Boundary tests on the entire placed image -/

namespace CVPRelease.MoveOne.Boundary

open LinftySVP.Algorithm (Memory Program State run WellFormed init)
open LinftySVP.Algorithm.Structured (At)
open RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open MatVec (Mat)
open NetTape (Plan)
open CVPRelease.Flow (Exit)
open CVP.Parameters (Cost)
open MoveInit.Boundary (saturated evenPivot badBins)

variable {P b o m n h u : ℕ} {e : ℤ} {X : Mat m n} {A : Basis m n}
  {H S : Program} {s : State} {ν : PMF (Exit (Coeff n))} {τ : Cost}

theorem empty_plan (B : Basis 0 0) (x : NetTape.Tape 0 0) :
    NetTape.prepare B 0 x = .rejected := by
  obtain ⟨hu,hv⟩ := NetFront.zero_bins x
  rw [NetTape.prepare,NetTape.atBins]
  change (if NetFront.u x ≤ 0 ∧ NetFront.v x ≤ 0 then
    NetTape.forModulus B 0 (NetFront.v x) (NetFront.modulus x)
      (NetFront.residueBlock x) (NetFront.signedBlock x) else .padding) = _
  rw [ite_eq_left ⟨hu.le,hv.le⟩]
  rfl

/-- At height and rank zero the adapter still runs, but there are no
guest calls. The following proof requires no specification at all of S. -/
theorem empty_run (B : Basis 0 0) (Y : Mat 0 0) (T : Cost)
    (entry : Entry P b o u 0 e Y s.mem) (live : s.halted = false) (well : WellFormed s)
    (site : At H s.pc (code s.pc S)) :
    ∃ ξ, Run H S s P b o u 0 e Y B T ξ := by
  classical
  obtain ⟨μ,g⟩ := MoveInit.physical B entry.arena.high entry.first live (parts site).1
  have step (y : Exit (NetTape.Tape 0 0)) :
      ∃ ξ, y ∈ μ.support → ∃ v, Bridge H S s P b o u e Y B y v ∧
        Dispatch H S v P b o u 0 e Y B T (NetTape.prepare B 0 y.value) ξ := by
    by_cases hy : y ∈ μ.support
    · obtain ⟨v,f⟩ := handoff entry well site g hy
      have w := f.ready
      have lay := w.arena.layout 0
      have planned := w.planned
      rw [empty_plan] at planned ⊢
      obtain ⟨t,sk,_,_⟩ := IssuedClip.rejected lay.outputHigh planned w.ports.args.cols
        w.ports.reserved.output w.live w.site
      exact ⟨_,fun _ => ⟨v,f,sk.delivered lay w.well w.clean rfl
        ((IssuedClip.skip_bound ..).trans (le_max_left ..)),show Local .. from ⟨t,sk,rfl⟩⟩⟩
    · exact ⟨PMF.pure ⟨0,y.state,0⟩,fun h => (hy h).elim⟩
  choose κ law using step
  have chain : Chain H S s P b o u 0 e Y B T μ κ := ⟨g,law⟩
  exact ⟨_,entry,linearIndependent_empty_type,well,chain.segment,μ,κ,chain,rfl⟩

/-- Arbitrary stale low words, including both branch flags. -/
noncomputable def initial (old : ℕ → ℤ) (pc : ℕ) : State :=
  let bank := Finsupp.onFinset (Finset.range 258) (fun i => if i < 258 then old i else 0)
    (by intro i hi; rw [Finset.mem_range]; by_contra h; simp [h] at hi)
  let a := (((bank.update 210 0).update 211 0).update 212 258).update 100 0
  let c := (((a.update 101 258).update 102 1).update 103 0).update 104 258
  { init c with pc := pc, time := 71 }

theorem empty_entry (old : ℕ → ℤ) (pc : ℕ) :
    Entry 258 258 258 0 0 1 (0 : Mat 0 0) (initial old pc).mem := by
  refine ⟨⟨le_rfl,le_rfl,le_rfl,le_rfl,apart_disjoint (.inl le_rfl)⟩,⟨?_,?_,?_⟩,
    ⟨?_,?_,?_,?_,?_⟩,fun i => Fin.elim0 i,?_⟩
  all_goals try solve | simp [initial,init,FasterSVP.RAM.init,Finsupp.update_apply]
  intro i hi
  change (((((((((Finsupp.onFinset _ _ _).update 210 0).update 211 0).update 212 258).update
    100 0).update 101 258).update 102 1).update 103 0).update 104 258) i = 0
  simp only [Finsupp.update_apply,Finsupp.onFinset_apply]
  split_ifs <;> first | rfl | omega

/-- The two empty intervals can coincide at the smallest allowed free base.
A live return still has the full 17-bit tape and the two reserved headers. -/
theorem empty (old : ℕ → ℤ) (pre post S : Program) (T : Cost) :
    let a := initial old pre.length
    let H := pre ++ code pre.length S ++ post
    ∃ ξ, Run H S a 258 258 258 0 0 1 (0 : Mat 0 0) 0 T ξ ∧
      ξ.map Exit.value = PMF.pure 0 ∧
      ∀ j ∈ ξ.support, j.state ∈ (run H j.ticks a).support ∧
        j.state.pc = pre.length + (821 + 16*S.length) ∧ j.state.mem 204 = 277 ∧
        j.state.mem 216 = 1 ∧ cursor j.state.mem = 279 ∧ Guest.Clean 277 j.state.mem := by
  intro a H
  obtain ⟨ξ,g⟩ := empty_run 0 0 T (empty_entry old pre.length) rfl
    (show WellFormed a from le_rfl) (embedded pre S post)
  refine ⟨ξ,g,?_,?_⟩
  · rw [g.valueLaw,NetTape.draw_zero_rank,PMF.pure_map,IssuedClip.clip_zero]
  intro j hj
  have result := g.result hj
  have next := result.pc
  rw [length] at next
  obtain ⟨w,header⟩ := g.reusable hj
  have tag := g.classified hj
  have clean := result.clean
  rw [request,empty_plan] at header tag clean
  refine ⟨g.segment.physical _ hj,next,w.bank,tag.1,?_,clean⟩
  rw [cursor,w.bank,Int.toNat_natCast,header,Int.toNat_natCast]
  rfl

/-- The same law supports both a local rejected pivot and a genuine call
with the signed factor -1, even though its residue draw exhausted. -/
theorem active {Y : Mat m 1} {B : Basis m 1} {ξ : PMF (Exit (Coeff 1))}
    (g : Run H S s P b o u 0 e Y B τ ξ) :
    (∃ j ∈ ξ.support, j.state ∈ (run H j.ticks s).support ∧ sample P 1 0 j.state = evenPivot ∧
      request P 0 B j.state = .rejected ∧ j.state.mem 216 = 1 ∧
      j.state.mem o = 0 ∧ Guest.Clean (p P m 1 0) j.state.mem) ∧
    (∃ j ∈ ξ.support, j.state ∈ (run H j.ticks s).support ∧ sample P 1 0 j.state = saturated ∧
      request P 0 B j.state = .ask ⟨B,1,-1⟩ ∧ j.state.mem 16 = -1 ∧
      j.state.mem (MoveInit.q P 1 0) = 1 ∧ j.state.mem (p P m 1 0) = ((Spec.svpBits B).length : ℤ)) := by
  constructor
  · obtain ⟨j,hj,bits,seen,eq⟩ := g.reaches evenPivot
    rw [MoveInit.Boundary.nonunit_plan] at eq
    have cl := g.classified hj
    have clean := (g.result hj).clean
    rw [eq] at cl clean
    have row := (g.result hj).row
    rw [cl.2.2.2] at row
    exact ⟨j,hj,seen,bits,eq,cl.1,row 0,clean⟩
  · obtain ⟨j,hj,bits,seen,eq⟩ := g.reaches saturated
    rw [MoveInit.Boundary.exhausted_plan] at eq
    have call := g.asked hj eq
    exact ⟨j,hj,seen,bits,eq,call.factor,call.change 0 0,call.wire.source.header⟩

theorem padding {Y : Mat m 1} {B : Basis m 1} {ξ : PMF (Exit (Coeff 1))}
    (g : Run H S s P b o u 2 e Y B τ ξ) :
    ∃ j ∈ ξ.support, j.state ∈ (run H j.ticks s).support ∧ sample P 1 2 j.state = badBins ∧
      request P 2 B j.state = .padding ∧ j.state.mem 216 = 0 ∧
      j.state.mem o = 0 ∧ Guest.Clean (p P m 1 2) j.state.mem := by
  obtain ⟨j,hj,bits,seen,eq⟩ := g.reaches badBins
  rw [MoveInit.Boundary.padding_plan] at eq
  have cl := g.classified hj
  have clean := (g.result hj).clean
  rw [eq] at cl clean
  have row := (g.result hj).row
  rw [cl.2.2.2] at row
  exact ⟨j,hj,seen,bits,eq,cl.1,row 0,clean⟩

end CVPRelease.MoveOne.Boundary
