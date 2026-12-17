import ExactCVP.ReleaseLayerInitFixture

/-! # Closed checks of the setup and of both placed continuations -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image, run → execute

namespace CVPRelease.LayerInit.Tests
open RouteKeysRAM.Tests (sentinel)

noncomputable def sourceMem := seed (signed 1) 0 signedHeap

theorem unprepared :
    sourceMem 20 = sentinel ∧ sourceMem 22 = sentinel ∧ sourceMem 107 = sentinel ∧
    sourceMem 115 = sentinel ∧ sourceMem 201 = sentinel ∧ sourceMem 207 = sentinel ∧
    sourceMem 209 = sentinel ∧ sourceMem 221 = sentinel ∧ sourceMem 256 = sentinel ∧
    sourceMem 345 = sentinel ∧ sourceMem 346 = sentinel ∧ sourceMem 347 = sentinel ∧
    sourceMem 348 = sentinel ∧ sourceMem 366 = sentinel ∧ sourceMem 416 = sentinel := by
  simp only [sourceMem,seed,Finsupp.onFinset_apply]
  decide

/-- The matrix lies below both source columns. At the join the complete
ID permutation is present, but the first home word is still dirty. -/
theorem signed_setup :
    Runs (signed 1).midWindow middle sourceMem 44 (writes (signed 1)) (fun v =>
      MiddleReady (signed 1) sourceMem v ∧
      v 107 = 323 ∧ v 108 = 339 ∧ v 109 = 342 ∧ v 201 = 345 ∧ v 207 = 348 ∧
      v 209 = 351 ∧ v 221 = 360 ∧ v 110 = 366 ∧ v 111 = 414 ∧ v 112 = 4 ∧ v 115 = 417 ∧
      v 345 = 0 ∧ v 346 = 1 ∧ v 347 = 2 ∧ v 348 = sentinel) := by
  apply (middle_run (signed_valid 1) (by unfold MiddleHigh; decide) (signed_input 1 0)).result
  intro v fr r
  have t := r.entry.input
  have b := r.entry.args
  exact ⟨r,t.tmp,t.keys,t.flags,r.entry.stream.ptr,r.entry.stream.table,b.hits,b.temp,b.outX,b.outR,
    b.divisor,r.endPtr,r.ids 0 (by decide),r.ids 1 (by decide),r.ids 2 (by decide),
    (fr 348 (by rw [mem_writes]; decide)).trans (by rfl)⟩

/-- Nonzero PC, a nonzero initial charge and a caller suffix. -/
theorem placed_middle :
    let s := initial sourceMem 13
    let P := caller withMiddle 13
    ∃ w z k, MiddleLinked P s (signed 1) w z k ∧
      execute P 44 s = PMF.pure w ∧ w.pc = 44 ∧ w.mem 347 = 2 ∧
      execute P (44+k) s = PMF.pure z ∧ z.pc = 474 ∧ z.halted = false ∧
      z.mem 212 = 1 ∧ z.mem 366 = -2 ∧ z.mem 381 = 3 ∧ z.mem 414 = 1 ∧
      z.mem 115 = 417 ∧ z.mem 257 = 1 ∧
      ∀ j ≤ 44+k, ∀ v ∈ (execute P j s).support, v.mem 119 = sentinel := by
  intro s P
  obtain ⟨w,z,k,r⟩ := withMiddle_placed (s := s) (signed_valid 1)
    (by unfold MiddleHigh; decide) (signed_input 1 0) rfl (placed withMiddle 13)
  have e := r.returned.value.emitted
  have len : (LayerJoin.hits (signed 1).table).length = 1 := by decide
  have first := e.read ⟨0,by decide⟩
  have req := r.initial.returned.value
  have stop := (r.returned.value.kept 115 (.inl (by decide))).trans req.endPtr
  refine ⟨w,z,k,r,r.initial.returned.span.run,r.initial.pc,req.ids 2 (by decide),
    r.returned.span.run,r.returned.pc,r.returned.live,e.input.args.count.trans (by rw [len]; rfl),
    (first.1 ⟨0,by decide⟩).trans (by decide),(first.1 ⟨15,by decide⟩).trans (by decide),
    first.2.trans (by decide),stop,?_,?_⟩
  · exact (r.returned.value.input.entry ⟨0,by decide⟩ ⟨0,by decide⟩).trans (by decide)
  · intro j hj y hy
    exact (r.reserved j hj y hy 119 (by decide) (by decide)).trans (by rfl)

/-- Empty setup pays for initialization and the failed loop test. The
divisor is wider than every address. -/
theorem empty_middle :
    let a := empty 258 (2^80)
    let m := seed a 0 dirty
    Runs a.midWindow middle m 26 (writes a)
      (fun v => MiddleReady a m v ∧ v 115 = 258 ∧ v 112 = (2:ℤ)^81 ∧
        ∀ q > 256, v q = m q) := by
  intro a m
  apply (middle_zero (a := a) (empty_valid (by decide) (by decide))
    (by unfold MiddleHigh; decide) rfl (empty_input ..)).result
  rintro v _ ⟨r,ptr,fr⟩
  exact ⟨r,ptr,r.entry.args.divisor.trans (by decide),fr⟩

theorem empty_root :
    let a := empty 257 1
    let m := seed a 4 dirty
    Runs (a.topWindow 4) root m 26 (writes a)
      (fun v => RootReady a 4 m v ∧ v 115 = 273 ∧ v 110 = 269 ∧ v 111 = 269 ∧
        v 204 = 4 ∧ ∀ q > 256, v q = m q) := by
  intro a m
  apply (root_zero (a := a) (B := 4) (empty_valid (by decide) (by decide))
    rfl (empty_input ..) (quota ..)).result
  rintro v _ ⟨r,ptr,fr⟩
  exact ⟨r,ptr,r.entry.args.outX,r.entry.args.outR,r.quota,fr⟩

/-- No-output quota still installs five IDs, and leaves the first empty
output cell alone even on return from the entire root. -/
theorem zero_quota :
    Runs (burst.topWindow 0) withRoot (seed burst 0 burstHeap) (rootBudget burst 0)
      (rootWrites burst 0) (fun z => ∃ w : Mem,
        RootReady burst 0 (seed burst 0 burstHeap) w ∧ w 276 = 4 ∧
        z 115 = 302 ∧ z 212 = 0 ∧ z 204 = 0 ∧ z 302 = sentinel) := by
  apply (withRoot_run (B := 0) burst_valid (burst_input 0) (quota ..) rfl).result
  rintro z fr ⟨w,ready,res,stop,_⟩
  have len : count burst 0 = 0 := by decide
  have sub := Finset.union_subset_union (Finset.Subset.refl (writes burst))
    (LayerJoin.root_subset burst.table (burst.top 0) 0)
  refine ⟨w,ready,ready.ids 4 (by decide),stop,res.emitted.input.args.count.trans ?_,
    res.remaining.trans ?_,(fr.mono sub 302 ?_).trans (by rfl)⟩
  · exact congrArg Nat.cast len
  · rfl
  · rw [root_arena (by decide)]
    decide

/-- Zero stride, six outputs from five rows, one unused unit of quota. -/
theorem placed_root :
    let s := initial (seed burst 7 burstHeap) 7
    let P := caller withRoot 7
    ∃ w z k, RootLinked P s burst 7 w z k ∧
      execute P 56 s = PMF.pure w ∧ w.pc = 38 ∧ w.mem 204 = 7 ∧ w.mem 115 = 330 ∧
      w.mem 201 = 272 ∧ w.mem 207 = 277 ∧ w.mem 209 = 282 ∧ w.mem 221 = 303 ∧
      w.mem 110 = 323 ∧ w.mem 111 = 323 ∧ w.mem 272 = 0 ∧ w.mem 276 = 4 ∧
      execute P (56+k) s = PMF.pure z ∧ z.pc = 476 ∧ z.halted = false ∧
      z.mem 212 = 6 ∧ z.mem 204 = 1 ∧ z.mem 115 = 330 ∧ z.mem 116 = sentinel := by
  intro s P
  obtain ⟨w,z,k,r⟩ := withRoot_placed (s := s) (B := 7) burst_valid (burst_input 7)
    (quota ..) rfl rfl (placed withRoot 7)
  have ready := r.initial.returned.value
  have b := ready.entry.args
  have result := r.returned.value
  have len : (LayerJoin.topHits burst.table 7).length = 6 := by decide
  exact ⟨w,z,k,r,r.initial.returned.span.run,r.initial.pc,ready.quota,ready.endPtr,
    ready.entry.stream.ptr,ready.entry.stream.table,b.hits,b.temp,b.outX,b.outR,
    ready.ids 0 (by decide),ready.ids 4 (by decide),r.returned.span.run,r.returned.pc,
    r.returned.live,result.emitted.input.args.count.trans (by rw [len]; rfl),
    result.remaining.trans (by rw [len]; rfl),
    (result.kept _ (.inl (by decide))).trans ready.endPtr,
    (result.kept 116 (.inl (by decide))).trans
      ((ready.kept 116 (.inr (.inr (.inr (.inl (by decide)))))).trans (by rfl))⟩

end CVPRelease.LayerInit.Tests
