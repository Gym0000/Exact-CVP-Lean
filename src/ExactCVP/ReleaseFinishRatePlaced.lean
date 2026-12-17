import ExactCVP.ReleaseFinishRateFrame

/-! # Placed returns with the original and polynomial prices -/

namespace CVPRelease.FinishRate

open LinftySVP.Algorithm (Program State run space WellFormed)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open CorrSpace (Plan)
open Spec (Basis Coeff)
open FlagImage (Local)

variable {c : Call} {s z : State} {H : Program} {r : ℚ} {m n a d k B : ℕ}
  {A : Basis m n} {t : Fin m → ℚ} {p : Plan} {us raw : List (Coeff n)} {b q : ℤ}

/-- Specialize the original clean-tail theorem directly. Both numerical
bounds use the incoming lengths, even when the checked count is zero. -/
theorem execute (h : ListReturn.Start p A t us raw a d r b q s)
    (here : Guest.Placed H s.pc (ListReturn.program s.pc)) :
    let D := ListReturn.layout p A t us raw a d b q
    let xs := CleanList.survivors A t us raw p.cap
    let out := Lists.finish A t r (CleanSetup.margin D) d a us raw
    let endAt := CleanSetup.nextFree D xs.length n
    let bound := cost p A t us raw a d b q s.pc
    ∃ z, Local H s z bound ∧ z.pc = s.pc+683 ∧
      z.mem 41 = (out.length:ℤ) ∧ z.mem 218 = (CleanSetup.dst D xs.length n:ℤ) ∧
      Edge.TableAt z.mem (z.mem 218).toNat out.get ∧ TrimRAM.readRows n z.mem = out ∧
      z.mem 248 = (endAt:ℤ) ∧ Guest.Clean endAt z.mem ∧ FlagBank.Before p.free s.mem z.mem ∧
      endAt = p.free + cells m n raw.length us.length xs.length ∧
      endAt.size ≤ max p.free.size (cellBits m n raw.length.size us.length.size) + 1 := by
  intro D xs out endAt bound
  obtain ⟨z,act,pc,len,addr,tab,rows,next,clean,before⟩ := ListReturn.execute h here
  have pay := price_le p A t us raw a d b q s.pc
  obtain ⟨k,hk,law⟩ := act.run
  have fine := nextFree_bound p A t us raw a d b q
  exact ⟨z,⟨⟨k,hk.trans pay,law⟩,act.time.trans (Nat.add_le_add_left pay _),act.live⟩,
    pc,len,addr,tab,rows,next,clean,before,fine.1,fine.2.2⟩

/-- Certificate for arbitrary old contents. The physical path retains
the Text contracts and the exact constituent execution witnesses. -/
structure Placed (c : Call) (r : ℚ) (H : Program) (s z : State) (k B : ℕ) : Prop where
  stages : ∃ v w y l u i j, Path c H s v w y l u z i j ∧ k = ticks c i j
  price : c.price ≤ B
  law : run H k s = PMF.pure z
  pc : z.pc = s.pc+683
  live : z.halted = false
  well : WellFormed z
  fuel : k ≤ B
  elapsed : z.time ≤ s.time+B
  peak : z.peak ≤ max s.peak (space s.mem) + 2*(z.time-s.time)
  writes : WritePrefix H s k (footprint c)
  frame : SameOutside (footprint c) s.mem z.mem
  out : CleanSetup.Output c.desc c.survivors.length (c.out r) z.mem
  cursor : z.mem 248 = (↑(c.p.free + cells c.m c.n c.R c.K c.survivors.length : ℕ))
  bits : (z.mem 248).toNat.size ≤ max c.p.free.size (cellBits c.m c.n c.R.size c.K.size) + 1
  during : ∀ i ≤ k, ∀ v ∈ (run H i s).support,
    v.halted = false ∧ s.time ≤ v.time ∧ v.time ≤ s.time+B ∧ v.peak ≤ z.peak ∧
    SameOutside (footprint c) s.mem v.mem ∧
    ∀ t, 256 < t → (t < c.p.free ∨ c.endAt ≤ t) → v.mem t = s.mem t

theorem placed_of_price (h : Ready c r s)
    (here : Guest.Placed H s.pc (ListReturn.program s.pc)) (pay : c.price ≤ B) :
    ∃ z k, Placed c r H s z k B := by
  obtain ⟨v,w,y,l,u,z,i,j,path,out,_⟩ := path h here
  obtain ⟨well,peak⟩ := path.peak h.live here
  have next : z.mem 248 = (c.endAt:ℤ) := out.next
  refine ⟨z,ticks c i j,⟨v,w,y,l,u,i,j,path,rfl⟩,pay,path.law,path.pc,
    path.clean.phase.path.live,well,path.duration.trans pay,
    path.time.trans (Nat.add_le_add_left pay _),peak,path.writes,path.frame,out,
    next.trans (congrArg Nat.cast c.end_eq),?_,?_⟩
  · rw [next, Int.toNat_natCast]
    exact c.end_size
  · intro a ha x hx
    obtain ⟨live,lo,hi,rest⟩ := path.during ha hx
    exact ⟨live,lo,hi.trans (Nat.add_le_add_left pay _),rest⟩

/-- The executable polynomial pays both the exact instruction count
and the actual elapsed RAM time at any placement. -/
theorem placed (h : Ready c r s) (here : Guest.Placed H s.pc (ListReturn.program s.pc)) :
    ∃ z k, Placed c r H s z k (cost c.p c.A c.t c.us c.raw c.a c.d c.b c.q c.pc) :=
  placed_of_price h here (price_le ..)

theorem Placed.resume (h : Placed c r H s z k B) (extra : ℕ) :
    run H (k+extra) s = run H extra z := Input.continue_run h.law extra

theorem Placed.tail (h : Placed c r H s z k B) (i : ℕ) (hi : c.endAt ≤ i) :
    z.mem i = s.mem i := by
  obtain ⟨_,_,_,_,_,_,_,path,rfl⟩ := h.stages
  have high := path.entry.bounds.high
  have top : c.p.free ≤ c.endAt := c.end_eq.symm ▸ Nat.le_add_right _ _
  exact (h.during _ le_rfl _ path.supported).2.2.2.2.2 i (by omega) (.inr hi)

/-- A batch bound applies to the very same physical return, without
passing the number of survivors or the current cursor as parameters. -/
theorem Batch.place {S : ℕ → Call} {F : ℕ → ℕ} {N x gap i : ℕ}
    (batch : Batch S F N x gap) (hi : i < N) (h : Ready (S i) r s)
    (here : Guest.Placed H s.pc (ListReturn.program s.pc)) :
    ∃ z k, Placed (S i) r H s z k
      ((S i).weight * unit (batchBits x (F 0).size gap.size (total S N).size)) ∧
      (z.mem 248).toNat.size ≤ batchBits x (F 0).size gap.size (total S N).size := by
  obtain ⟨z,j,cert⟩ := placed_of_price h here (batch.price hi)
  refine ⟨z,j,cert,?_⟩
  rw [cert.out.next, Int.toNat_natCast]
  exact batch.endpoint_bits hi

#print axioms execute
#print axioms placed_of_price
#print axioms placed
#print axioms Placed.tail
#print axioms Batch.place

end CVPRelease.FinishRate
