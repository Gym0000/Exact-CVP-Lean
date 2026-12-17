import ExactCVP.ReleaseAppendRootsExamples

/-! # Placed boundary executions at nonzero PCs -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.AppendRoots
open CVP.IntegerAveraging
open LayerInit (Source Valid)
open EmitPairs (Trace forward)
open Edge (Log ExactRun loopLog)
open Chunks (Access blockLog indirect)

namespace Tests
open LayerInit.Tests (initial caller seed burst burstHeap)
open RouteKeysRAM.Tests (sentinel)
open PeelRAM (answer)
open Forest (roots)

/-- Two different tree depths at one guard, with a nonempty old prefix.
The first unused coefficient word stays dirty even at intermediate ticks. -/
theorem two_trees :
    let P := caller Forest.loop 43
    let s := initial memory 43
    ∃ z k y f, Forest.Execution P 280 prior trees s z k ∧
      execute P f s = PMF.pure y ∧ y.pc = 43 ∧ y.mem 117 = 8 ∧ y.mem 119 = 1 ∧
      WordsAt y.mem 280 [42,-9,-3,-2,-1,-2,-1,0] ∧
      execute P k s = PMF.pure z ∧ z.pc = 1036 ∧ z.halted = false ∧
      z.mem 117 = 10 ∧ z.mem 118 = 280 ∧ z.mem 119 = 0 ∧
      WordsAt z.mem 280 [42,-9,-3,-2,-1,-2,-1,0,3,-1] ∧
      (∀ i ≤ k, ∀ u ∈ (execute P i s).support, u.mem 290 = sentinel ∧ u.mem 269 = 7) ∧
      RouteKeysRAM.Paid P s z k ∧ z.time ≤ s.time + Forest.time trees 2 43 := by
  intro P s
  have site : At P s.pc (Forest.image s.pc) := LayerInit.Tests.placed Forest.loop 43
  obtain ⟨z,k,r⟩ := Forest.walk (s := s) layout ready rfl site
  obtain ⟨y,f,_,go,pc,mid,_⟩ :=
    r.guard ready (pre := [tree₁]) (post := [tree₂]) rfl
  obtain ⟨data,len,half⟩ := values
  have done := r.returned rfl site
  have part : cw (prior++roots [tree₁]) = [42,-9,-3,-2,-1,-2,-1,0] := by
    rw [show roots [tree₁] = tree₁.roots from List.append_nil _,
      show cw (prior++tree₁.roots) = cw prior ++ cw tree₁.roots from List.flatMap_append,
      show cw tree₁.roots = [-3,-2,-1,-2,-1,0] from PeelRAM.Tests.burst_value.1]
    rfl
  refine ⟨z,k,y,f,r,go,pc,?_,mid.controller.remaining,?_,r.run,done.pc,done.live,
    ?_,r.result.ptr,r.result.remaining,?_,?_,RouteKeysRAM.paid_of_run r.run done.live,done.time⟩
  · unfold roots at half
    rw [mid.controller.stored,half]; rfl
  · rw [← part]; exact mid.controller.words
  · rw [r.result.stored,len]; rfl
  · rw [← data]; exact r.result.words
  · intro i hi u hu
    have keep := (r.saved layout ready rfl site hi hu).2.2.2
    have stop : Forest.finish 280 prior trees = 290 := by
      rw [Forest.finish,cursor,len]
    exact ⟨(keep 290 (by decide) (.inr (.inl ⟨stop.le,by decide⟩))).trans dirty.2.2.2.2.2.2.1,
      (keep 269 (by decide) (.inl (by decide))).trans (by rfl)⟩

noncomputable def install (m : Mem) (old left : ℕ) :=
  ((m.update 117 old).update 118 257).update 119 (left+1 : ℕ)

theorem install_entry {a : Source} {B : ℕ} {m : Mem} (valid : Valid a)
    (e : PeelRAM.Entry a B m) (old left : ℕ) : PeelRAM.Entry a B (install m old left) := by
  apply keep_entry e (Below.of_bases valid.high valid.srcHigh valid.matHigh valid.pathsHigh)
  · intro q _ hi
    simp [install,Finsupp.update_apply,show q ≠ 117 by omega,show q ≠ 118 by omega,
      show q ≠ 119 by omega]
  · intro q hi
    simp [install,Finsupp.update_apply,show q ≠ 117 by omega,show q ≠ 118 by omega,
      show q ≠ 119 by omega]

/-- Six actual rows at stride zero, with an arbitrary previous count and
arbitrary positive remaining count. No high copy accesses are executed. -/
theorem zero_stride (xs : List (Vec burst.n)) (left : ℕ) :
    let P := caller combined 17
    let m := PeelRAM.Tests.install (seed burst 0 burstHeap) 7
    let s := initial (install m xs.length left) 17
    ∃ w z k, Linked P burst 7 257 left xs s w z k ∧
      execute P (k+13) s = PMF.pure z ∧ z.pc = 981 ∧
      z.mem 117 = ((xs.length+6 : ℕ) : ℤ) ∧ z.mem 118 = 257 ∧
      z.mem 119 = (left : ℤ) ∧ z.mem 212 = 6 ∧ z.mem 204 = 1 ∧
      readback burst.n z.mem = xs++answer burst 7 ∧
      Chunks.Follows P w (List.replicate 13 none) ∧
      ∀ j ≤ 13, ∀ u ∈ (execute P j w).support, ∀ q > 256, u.mem q = w.mem q := by
  intro P m s
  have valid := LayerInit.Tests.burst_valid
  have e : PeelRAM.Entry burst 7 s.mem := install_entry valid
    (PeelRAM.Tests.install_entry valid (LayerInit.Tests.burst_input 0) 7) _ _
  have c : Controller 257 (left+1) xs s.mem := by
    refine ⟨by decide,?_,?_,?_,?_⟩
    · simp [s,initial,install,Finsupp.update_apply]
    · simp [s,initial,install,Finsupp.update_apply]
    · simp [s,initial,install,Finsupp.update_apply]
    · intro i
      have h := i.isLt.trans_le (cw_size _).le
      change i.val < xs.length*0 at h
      omega
  have room : RoomFor burst 7 257 xs := by
    apply RoomFor.of_quota
    change 257+xs.length*0+7*0 ≤ 262
    omega
  obtain ⟨w,z,k,r⟩ := link (s := s) valid (by decide) e.input e.total c room rfl
    (LayerInit.Tests.placed combined 17)
  have count : (answer burst 7).length = 6 := by decide
  obtain ⟨go,fr,noIO,_⟩ := r.collector.no_words (.inr rfl)
  have out := r.returned.value
  refine ⟨w,z,k,r,LayerJoin.follow r.peel.returned.span.run go,r.returned.pc,?_,
    out.controller.ptr,out.controller.remaining,?_,?_,out.controller.read,noIO,fr⟩
  · rw [out.copied.stored,count]
  · rw [out.actual,count]; rfl
  · rw [out.unused,count]; rfl

/-- Zero quota after a real middle pass at positive stride. -/
theorem zero_quota :
    let a := LayerInit.Tests.signed 1
    let P := caller combined 13
    let s := initial (install (PeelRAM.Tests.install LayerInit.Tests.sourceMem 0) 0 0) 13
    ∃ w z k, Linked P a 0 257 0 [] s w z k ∧ execute P (k+13) s = PMF.pure z ∧
      z.mem 117 = 0 ∧ z.mem 119 = 0 ∧ z.mem 212 = 0 ∧ z.mem 115 = 441 ∧
      z.mem 257 = 1 ∧ z.mem 366 = -2 ∧ Chunks.Follows P w (List.replicate 13 none) := by
  intro a P s
  have valid := LayerInit.Tests.signed_valid 1
  have e : PeelRAM.Entry a 0 s.mem := install_entry valid
    (PeelRAM.Tests.install_entry valid (LayerInit.Tests.signed_input 1 0) 0) _ _
  have c : Controller 257 (0+1) ([] : List (Vec a.n)) s.mem :=
    by apply Controller.empty (by decide) <;> simp [s,initial,install,Finsupp.update_apply]
  obtain ⟨w,z,k,r⟩ := link (s := s) valid (by decide) e.input e.total c
    (RoomFor.of_quota (by decide)) rfl (LayerInit.Tests.placed combined 13)
  have nil := PeelRAM.zero_quota a
  obtain ⟨go,fr,noIO,_⟩ := r.collector.no_words (.inl (by rw [nil]; rfl))
  have kept := fr 13 le_rfl z (by rw [go]; simp)
  have out := r.returned.value
  have cells := r.peel.returned.value.header.input.resident
  let i : Fin (PeelRAM.bottom a).u := ⟨0,by decide⟩
  refine ⟨w,z,k,r,LayerJoin.follow r.peel.returned.span.run go,?_,out.controller.remaining,
    ?_,out.free.trans (by decide),?_,?_,noIO⟩
  · rw [out.copied.stored,nil]; rfl
  · rw [out.actual,nil]; rfl
  · exact (kept 257 (by decide)).trans ((cells.matrix ⟨0,by decide⟩ ⟨0,by decide⟩).trans (by decide))
  · exact (kept 366 (by decide)).trans ((cells.coeff i ⟨0,by decide⟩).trans (by decide))

#print axioms two_trees
#print axioms install_entry
#print axioms zero_stride
#print axioms zero_quota

end Tests
end CVPRelease.AppendRoots
