import ExactCVP.ReleasePeelRAMExamples

/-! # Placed executions in dirty caller images -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.PeelRAM
open LayerInit (Source Valid nextSource)

namespace Tests
open LayerInit.Tests (initial)
open RouteKeysRAM.Tests (sentinel)

noncomputable def clipped := initial (memory 0 2 5 burstX burstR) 17
noncomputable def orderTest := initial (memory 1 2 3 mixedX mixedR) 31
noncomputable def repeatTest := initial (memory 2 1 2 octetX octetR) 8

theorem dirty :
    orderTest.mem 116 = 3 ∧ orderTest.mem 204 = sentinel ∧ orderTest.mem 212 = sentinel ∧
    orderTest.mem 201 = sentinel ∧ orderTest.mem 256 = sentinel ∧ orderTest.mem 269 = sentinel ∧
    orderTest.mem 282 = sentinel ∧ orderTest.mem 324 = sentinel ∧ orderTest.mem 370 = sentinel ∧
    orderTest.mem 375 = sentinel := by
  simp only [orderTest,initial,memory,install,Finsupp.update_apply,LayerInit.Tests.seed,
    Finsupp.onFinset_apply]
  decide

/-- j = 0. The root receives 5 in register 204 on tick 5, then clips
its second burst while leaving both copies of the repeated answers. -/
theorem clipped_run :
    ∃ z q k, Physical (image 17) burst 5 clipped z k ∧
      execute (image 17) 5 clipped = PMF.pure q ∧ q.pc = 492 ∧ q.mem 204 = 5 ∧
      execute (image 17) k clipped = PMF.pure z ∧ z.pc = 961 ∧
      z.mem 110 = 323 ∧ z.mem 111 = 328 ∧ z.mem 115 = 333 ∧ z.mem 212 = 5 ∧
      z.mem 204 = 0 ∧ z.mem 116 = 5 ∧ WordsAt z.mem 323 [-3,-2,-1,-2,-1] := by
  obtain ⟨z,k,r⟩ := placed (a := burst) (s := clipped) (B := 5)
    (single_valid _ (by decide) _ _) (by decide)
    (single_input _ _ (by decide) (by decide) _ _) rfl (located 17)
  obtain ⟨_,q,_,_,_,run,_,site,quota,_,_⟩ := r.zero_depth rfl
  obtain ⟨vals,len,x,p,stop⟩ := clipped_value
  have o := r.returned.value
  refine ⟨z,q,k,r,run,site,quota,r.returned.span.run,r.returned.pc,?_,?_,?_,?_,?_,o.total,?_⟩
  · rw [o.base,x]; rfl
  · rw [o.pathBase,p]; rfl
  · rw [o.free,stop]; rfl
  · rw [o.count,len]; rfl
  · rw [o.left,len]; rfl
  · rw [← x,← vals]; exact o.words

/-- The answer count may exceed u. Here the final path and coefficient
slots are unused, and every prefix leaves their wide sentinels intact. -/
theorem six_from_five :
    let s := initial (memory 0 2 7 burstX burstR) 6
    ∃ z k, Physical (image 6) burst 7 s z k ∧ z.mem 212 = 6 ∧ z.mem 204 = 1 ∧
      z.mem 115 = 343 ∧ WordsAt z.mem 329 [-3,-2,-1,-2,-1,0] ∧
      ∀ j ≤ k, ∀ v ∈ (execute (image 6) j s).support,
        v.mem 335 = sentinel ∧ v.mem 342 = sentinel := by
  intro s
  obtain ⟨z,k,r⟩ := placed (a := burst) (s := s) (B := 7)
    (single_valid _ (by decide) _ _) (by decide)
    (single_input _ _ (by decide) (by decide) _ _) rfl (located 6)
  obtain ⟨vals,len,x,_,stop⟩ := burst_value
  have o := r.returned.value
  refine ⟨z,k,r,?_,?_,?_,?_,?_⟩
  · rw [o.count,len]; rfl
  · rw [o.left,len]; rfl
  · rw [o.free,stop]; rfl
  · rw [← x,← vals]; exact o.words
  · intro j hj v hv
    have dirt : s.mem 335 = sentinel ∧ s.mem 342 = sentinel := by
      simp only [s,initial,memory,install,Finsupp.update_apply,LayerInit.Tests.seed,
        Finsupp.onFinset_apply]
      decide
    exact ⟨(r.inactive hj hv (q := 335) (by decide) (by decide) (by unfold Active; decide)).trans
      dirt.1,(r.inactive hj hv (q := 342) (by decide) (by decide) (by unfold Active; decide)).trans
      dirt.2⟩

/-- Empty input at the minimum pointer, with arbitrary depth and quota.
The N register is wider than any low address. -/
theorem empty_run (j B : ℕ) :
    let a := blank j
    let s := initial (install (LayerInit.Tests.seed a 0 LayerInit.Tests.dirty) B) 12
    ∃ z k, Physical (image 12) a B s z k ∧ z.pc = 956 ∧ z.mem 102 = 0 ∧
      z.mem 212 = 0 ∧ z.mem 204 = (B : ℤ) ∧ z.mem 115 = ((258+4*B : ℕ) : ℤ) ∧
      ∀ l ≤ k, ∀ v ∈ (execute (image 12) l s).support, ∀ q > 256, v.mem q = s.mem q := by
  intro a s
  obtain ⟨z,k,r⟩ := placed (s := s) (blank_valid j) (by change 257 < 258; decide)
    (blank_input j B) rfl (located 12)
  have out := r.returned.value
  obtain ⟨len,left,stop⟩ := out.empty_rows rfl
  refine ⟨z,k,r,r.returned.pc,out.level,len,left,?_,r.no_cells rfl rfl⟩
  rw [stop,show (blank j).n = 0 from rfl,Nat.mul_zero,Nat.add_zero, Nat.zero_add,Nat.mul_comm B]
  rfl

/-- Zero quota does not bypass the first physical transition. The old
matrix and the signed midpoint survive the entire suffix. -/
theorem zero_run :
    let a := LayerInit.Tests.signed 1
    let s := initial (install LayerInit.Tests.sourceMem 0) 13
    ∃ z k, Physical (image 13) a 0 s z k ∧
      z.mem 212 = 0 ∧ z.mem 204 = 0 ∧ z.mem 110 = 441 ∧ z.mem 115 = 441 ∧
      z.mem 257 = 1 ∧ z.mem 366 = -2 ∧ z.mem 381 = 3 ∧ z.mem 414 = 1 := by
  intro a s
  have h := LayerInit.Tests.signed_valid 1
  obtain ⟨z,k,r⟩ := placed (s := s) h (by decide)
    (install_entry h (LayerInit.Tests.signed_input 1 0) 0) rfl (located 13)
  have o := r.returned.value
  have cells := o.header.input.resident
  let first : Fin (bottom a).u := ⟨0,by decide⟩
  obtain ⟨len,left,x,p⟩ := o.zero
  have stop : z.mem 115 = 441 := o.free.trans (by decide)
  exact ⟨z,k,r,len,left,x.trans (p.trans stop),stop,
    (cells.matrix ⟨0,by decide⟩ ⟨0,by decide⟩).trans (by decide),
    (cells.coeff first ⟨0,by decide⟩).trans (by decide),
    (cells.coeff first ⟨15,by decide⟩).trans (by decide),
    (cells.paths first).trans (by decide)⟩

#print axioms dirty
#print axioms clipped_run
#print axioms six_from_five
#print axioms empty_run
#print axioms zero_run

end Tests
end CVPRelease.PeelRAM
