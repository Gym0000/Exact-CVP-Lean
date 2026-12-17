import ExactCVP.ReleaseMoveOneReset

/-! # Charged exits and bounds for reuse in a larger caller -/

namespace CVPRelease.MoveOne

open LinftySVP.Algorithm (Program State run WellFormed bits space)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered.Main (Window)
open Spec (Basis Coeff svpBits)
open MatVec (Mat)
open CVPRelease.Flow (Exit Segment)
open CVP.Parameters (Cost)
open ClipRAM (sum_width)
open IssuedClip (product_size)

variable {P b o m n h u : ℕ} {e : ℤ} {X : Mat m n} {A : Basis m n}
  {H S : Program} {s : State} {ν : PMF (Exit (Coeff n))}
  {τ : Cost} {j : Exit (Coeff n)}

theorem unit_ge (W : Window) (L k : ℕ) : k ≤ W.unit L * k := by
  rw [← QueryRAM.charge_eq]
  exact Issued.charge_ge ..

theorem fuel_le_cost (S : Program) (τ : Cost) (A : Basis m n) (X : Mat m n)
    (e : ℤ) (P h pc o u : ℕ) : fuel S τ A X e P h pc o u ≤ cost S τ A X e P h pc o u := by
  have early : MoveInit.totalTicks n h ≤ MoveInit.totalCost P n h pc :=
    Nat.add_le_add (unit_ge ..) (unit_ge ..)
  have link : 19 ≤ fee P m n h u e (pc+336) := Issued.charge_ge ..
  rw [fuel,cost,← Nat.add_assoc]
  exact Nat.add_le_add_right (Nat.add_le_add early link) _

/-- Only binary lengths of the base and of the placement enter the adapter fee. -/
theorem bank_size (P m n h : ℕ) :
    (p P m n h).size ≤ P.size + 3*n.size + 2*m.size + h.size + 20 := by
  have hz : (z P n h).size ≤ P.size + 2*n.size + h.size + 12 := MoveInit.next_size ..
  have := sum_width (z P n h) m
  have := sum_width (z P n h + m) (2+2*(m*n))
  have := product_size m n
  have := product_size 2 (m*n)
  have := sum_width 2 (2*(m*n))
  have : (2:ℕ).size = 2 := by decide
  unfold p r QueryRAM.count
  omega

theorem limit_size (P h : ℕ) (A : Basis m n) :
    (limit P h A).size ≤ P.size + 3*n.size + 2*m.size + h.size +
      5*(SvcRate.queryWidth ((svpBits A).length + h)).size + 36 := by
  let l := SvcRate.queryWidth ((svpBits A).length + h)
  have bound : (limit P h A).size ≤ (p P m n h).size + 5*l.size + (0:ℕ).size + (0:ℕ).size + 16 :=
    (Nat.size_le_size (le_max_left ..)).trans (IssuedClip.address_bound (p P m n h) l 0 0)
  have := bank_size P m n h
  have : (0:ℕ).size = 0 := rfl
  change _ ≤ _ + 5*l.size + 36
  omega

theorem fee_bound (P m n h u : ℕ) (e : ℤ) (pc : ℕ) :
    let a := P.size + 3*n.size + 2*m.size + h.size + pc.size + 20
    fee P m n h u e (pc+336) ≤ (1 + 3*a + (bits e + u.size + a + 3)^2)*19 := by
  intro a
  have hpc := sum_width pc 355
  have : (355:ℕ).size = 9 := by decide
  have := bank_size P m n h
  have width : (max (p P m n h) (pc+355)).size ≤ a := by
    unfold a
    apply ClipRAM.max_width <;> omega
  unfold fee QueryRAM.charge
  rw [DenomRAM.addrLen_eq]
  change (1 + 3*(max (p P m n h) (pc+355)).size +
    (bits e + u.size + (max (p P m n h) (pc+355)).size + 3)^2)*19 ≤ _
  gcongr

/-- With the same dimensions, basis and height, the bound is linear in
the number of draws, also for bases that depend on the sampled replies. -/
theorem growth (A : Basis m n) (h : ℕ) (bases : ℕ → ℕ)
    (step : ∀ i, bases (i+1) ≤ limit (bases i) h A) (k : ℕ) :
    bases k ≤ bases 0 + k*increment h A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact (step k).trans (by rw [limit_eq]; exact Nat.add_le_add_right ih _)

def resetCost (P h u : ℕ) (e : ℤ) (A : Basis m n) (pc : ℕ) :=
  QueryRAM.charge (limit P h A) (pc+13) (bits e + u.size) 13

namespace Run

variable (g : Run H S s P b o u h e X A τ ν)
include g

theorem charged : Segment H s (cost S τ A X e P h s.pc o u) ν :=
  g.segment.weaken (fuel_le_cost ..)

/-- The three actual elapsed times telescope. The adapter carries a sum
over precisely the nineteen instructions fetched along this path. -/
theorem bill (hj : j ∈ ν.support) :
    ∃ (y : Exit (NetTape.Tape n h)) (v : State),
      Bridge H S s P b o u e X A y v ∧
      y.value = sample P n h j.state ∧
      DenomRAM.Billed H y.state v 19 ∧
      j.state ∈ (run H (j.ticks - (y.ticks+19)) v).support ∧
      j.state.time - s.time =
        (y.state.time - s.time) + (v.time - y.state.time) + (j.state.time - v.time) ∧
      y.state.time - s.time ≤ MoveInit.totalCost P n h s.pc ∧
      v.time - y.state.time ≤ fee P m n h u e (s.pc+336) ∧
      j.state.time - v.time ≤ serviceCost S τ A X e P h s.pc o u := by
  obtain ⟨μ,κ,chain,rfl⟩ := g.coupled
  obtain ⟨y,hy,t,ht,rfl⟩ := mem_joined.mp hj
  obtain ⟨v,f,d⟩ := chain.next y hy
  have late := d.delivered.physical.physical _ ht
  have := KernelRAM.elapsed (chain.draw.segment.physical _ hy)
  have := KernelRAM.elapsed f.paid.member
  have := KernelRAM.elapsed late
  have time := (d.delivered.valid _ ht).2.2.2.1
  rw [f.pc] at time
  have := f.draw.time
  have := f.time
  refine ⟨y,v,f,(f.observe d ht).symm,f.paid.bill,?_,?_,by omega,by omega,?_⟩
  · change t.state ∈ (run H (y.ticks + (19+t.ticks) - (y.ticks+19)) v).support
    rwa [← Nat.add_assoc,Nat.add_sub_cancel_left]
  · change t.state.time - s.time = _ + (t.state.time - v.time)
    omega
  · change t.state.time - v.time ≤ _
    unfold serviceCost
    omega

/-- A returning segment including the optional reset. The caller can place
a second copy at the fall-through PC with exactly the original ABI. -/
theorem repeatable (site : At H (s.pc+(code s.pc S).length)
    (resetProgram (s.pc+(code s.pc S).length))) :
    let B := cost S τ A X e P h s.pc o u + resetCost P h u e A (s.pc+(code s.pc S).length)
    ∃ ξ : PMF (Exit (Coeff n)), Segment H s B ξ ∧ ξ.map Exit.value = ν.map Exit.value ∧
      ∀ t ∈ ξ.support, t.state.pc = s.pc+(code s.pc S).length+13 ∧ t.state.halted = false ∧
        WellFormed t.state ∧ t.state.time ≤ s.time+B ∧ Edge.RowAt t.state.mem o t.value ∧
        ∃ base, P < base ∧ base ≤ limit P h A ∧ Entry base b o u h e X t.state.mem := by
  intro B
  let pc := s.pc+(code s.pc S).length
  let R (j : Exit (Coeff n)) (v : State) (k : ℕ) :=
    QueryRAM.Returned (resetWindow P h u e A) H j.state v resetText k 13 resetWrites ∧
    v.pc = pc+13 ∧ WellFormed v ∧ Entry (MoveOne.cursor j.state.mem) b o u h e X v.mem ∧
    Edge.RowAt v.mem o j.value
  have next (j : Exit (Coeff n)) (hj : j ∈ ν.support) :
      ∃ v k, run H k j.state = PMF.pure v ∧ k ≤ resetCost P h u e A pc ∧
        Edge.rowView v.mem o n = id j.value ∧ R j v k := by
    have eq := (g.result hj).pc
    obtain ⟨t,ret,last,wf,entry,row,_⟩ := g.reset hj (by rw [eq]; exact site)
    rw [eq] at last
    exact ⟨t,13,ret.law,Issued.charge_ge ..,funext row,ret,last,wf,entry,row⟩
  obtain ⟨f,seg,law,path⟩ := IssuedClip.Flow.postprocess g.charged
    (fun v => Edge.rowView v.mem o n) id R next
  rw [PMF.map_id] at law
  refine ⟨_,seg,law,?_⟩
  intro t ht
  obtain ⟨j,hj,rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
  obtain ⟨_,value,_,_,ret,last,wf,entry,row⟩ := path j hj
  obtain ⟨lo,hi,_⟩ := g.cursor hj
  have time := ret.time
  rw [last] at time
  have tm : (f j).state.time ≤ s.time + B := by
    unfold B
    rw [← Nat.add_assoc]
    exact time.trans (Nat.add_le_add_right (g.result hj).time _)
  exact ⟨last,ret.live,wf,tm,by rw [value]; exact row,_,lo,hi.trans (limit_eq P h A).ge,entry⟩

end Run
end CVPRelease.MoveOne
