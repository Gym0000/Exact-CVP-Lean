import ExactCVP.ReleasePeelRAMTests

/-! # Genuine online records and two middle visits in a single image -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.PeelRAM
open LayerInit (Source Valid nextSource)

namespace Tests
open RouteKeysRAM.Tests (sentinel)
open CVP.PairStream

/-- The six original online occurrences for the order-sensitive test. -/
def original (i : Fin mixed.u) : RouteLayer.Item mixed.N mixed.n :=
  ⟨(⟨0,by decide⟩,decide (i.val = 2 ∨ i.val = 5)),
   [(if i.val = 1 ∨ i.val = 4 then ⟨0,by decide⟩ else ⟨1,by decide⟩,decide (3 ≤ i.val))],mixed.X i⟩

theorem packed (i : Fin mixed.u) : (mixed.R i,mixed.X i) = RouteLayer.pack (original i) := by
  apply Prod.ext
  · change mixed.R i = RouteWord.route (original i)
    change Fin 6 at i
    fin_cases i <;> rfl
  · rfl

noncomputable def online :=
  (outputs (RouteKey.rowRules mixed.M (Shear.order mixed.d mixed.m)) (List.ofFn original)).take 3

theorem online_order : cw online = [3,-1] := by
  have eq : answer mixed 3 = online := ofFn_chronological 3 original packed (fun _ => rfl)
  rw [← eq]
  exact mixed_value.1

theorem ordered_run :
    ∃ z k, Physical (image 31) mixed 3 orderTest z k ∧
      execute (image 31) k orderTest = PMF.pure z ∧ z.pc = 975 ∧
      z.mem 110 = 370 ∧ z.mem 111 = 373 ∧ z.mem 115 = 376 ∧ z.mem 212 = 2 ∧
      z.mem 204 = 1 ∧ z.mem 116 = 3 ∧ z.mem 373 = 0 ∧ z.mem 374 = 0 ∧
      WordsAt z.mem 370 [3,-1] ∧ Edge.TableAt z.mem 370 online.get ∧
      ∀ j ≤ k, ∀ v ∈ (execute (image 31) j orderTest).support,
        v.mem 119 = orderTest.mem 119 ∧ v.mem 327 = orderTest.mem 327 ∧ v.mem 375 = sentinel := by
  have h : Valid mixed := single_valid _ (by decide) _ _
  obtain ⟨z,k,r⟩ := placed (s := orderTest) (B := 3) h (by decide)
    (single_input _ _ (by decide) (by decide) _ _) rfl (located 31)
  obtain ⟨vals,len,x,p,stop⟩ := mixed_value
  have o := r.returned.value
  have eq : answer mixed 3 = online := ofFn_chronological 3 original packed (fun _ => rfl)
  have paths : ∀ i < online.length, z.mem (routes mixed 3+i) = 0 :=
    (o.ofFn original packed (fun _ => rfl)).2.2.2
  rw [← eq,len,p] at paths
  have words := o.words
  rw [x] at words
  refine ⟨z,k,r,r.returned.span.run,r.returned.pc,?_,?_,?_,?_,?_,o.total,
    paths 0 (by decide),paths 1 (by decide),?_,?_,?_⟩
  · rw [o.base,x]; rfl
  · rw [o.pathBase,p]; rfl
  · rw [o.free,stop]; rfl
  · rw [o.count,len]; rfl
  · rw [o.left,len]; rfl
  · rw [← vals]; exact words
  · rw [← eq]; exact (words_iff ..).mp words
  · intro j hj v hv
    have sentinelAt : orderTest.mem 375 = sentinel := by
      simp only [orderTest,LayerInit.Tests.initial,memory,install,Finsupp.update_apply,
        LayerInit.Tests.seed,Finsupp.onFinset_apply]
      decide
    exact ⟨r.reserved h (by decide) hj hv (by decide) (by decide),
      r.inactive_middle hj hv (i := 0) (by decide) (by decide) (by decide) (by decide)
        (by unfold Active; decide),
      (r.inactive hj hv (q := 375) (by decide) (by decide) (by unfold Active; decide)).trans
        sentinelAt⟩

/-- Two positive tests both branch to PC 11. The first output survives
the second pass and root. No extra root quota is consumed. -/
theorem repeated_site :
    let P := image 8
    ∃ z k u f x y, Physical P octet 2 repeatTest z k ∧
      Guard (window octet 2) P octet 2 repeatTest z k 1 u f ∧
      execute P 1 repeatTest = PMF.pure x ∧ execute P (f+1) repeatTest = PMF.pure y ∧
      x.pc = 11 ∧ y.pc = 11 ∧ u.mem 102 = 1 ∧ u.mem 103 = 4 ∧ u.mem 113 = 362 ∧
      z.mem 346 = -7 ∧ z.mem 349 = 5 ∧ z.mem 399 = -5 ∧ z.mem 400 = 3 ∧
      z.mem 110 = 430 ∧ z.mem 430 = -1 ∧ z.mem 115 = 434 ∧
      z.mem 212 = 1 ∧ z.mem 204 = 1 ∧ z.pc = 952 ∧
      z.time ≤ repeatTest.time + timeBound octet 2 8 := by
  intro P
  have h : Valid octet := single_valid _ (by decide) _ _
  obtain ⟨z,k,r⟩ := placed (s := repeatTest) (B := 2) h (by decide)
    (single_input _ _ (by decide) (by decide) _ _) rfl (located 8)
  obtain ⟨u,f,g⟩ := r.guard h (enough ..) rfl (located 8) (i := 1) (by decide)
  obtain ⟨y,_,_,_,_,_,_,ysite,yrun,_,_,_⟩ := g.visit (by decide)
  obtain ⟨_,_,_,_,_,mid,_⟩ := r.parts
  have first : ∃ x : CPU, execute P 1 repeatTest = PMF.pure x ∧ x.pc = 11 := by
    cases mid.history with
    | done level => exact (absurd level (by decide))
    | more step _ => exact ⟨_,step.test,step.site⟩
  obtain ⟨x,xrun,xsite⟩ := first
  have one := g.resident (descend_valid h (by decide) 1).1
  have o := r.returned.value
  have two := o.header.input.resident
  obtain ⟨vals,len,ptr,_,stop⟩ := octet_value
  have data := o.words
  rw [ptr,vals,wordsAt_cons] at data
  refine ⟨z,k,u,f,x,y,r,g,xrun,yrun,xsite,ysite,g.level,
    g.entry.input.rows.trans (by decide),g.entry.input.free.trans (by decide),
    (one.coeff ⟨0,by decide⟩ ⟨0,by decide⟩).trans (by decide),
    (one.coeff ⟨3,by decide⟩ ⟨0,by decide⟩).trans (by decide),
    (two.coeff ⟨0,by decide⟩ ⟨0,by decide⟩).trans (by decide),
    (two.coeff ⟨1,by decide⟩ ⟨0,by decide⟩).trans (by decide),
    ?_,data.1,?_,?_,?_,r.returned.pc,time_le r⟩
  · rw [o.base,ptr]; rfl
  · rw [o.free,stop]; rfl
  · rw [o.count,len]; rfl
  · rw [o.left,len]; rfl

#print axioms packed
#print axioms online_order
#print axioms ordered_run
#print axioms repeated_site

end Tests
end CVPRelease.PeelRAM
