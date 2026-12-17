import ExactCVP.ReleaseListMeterGrid

/-! # Original-wire prices and the actual memory at the live return -/

namespace CVPRelease.ListMeter

open LinftySVP.Algorithm (State Program bits)
open CVP.Parameters (Cost HasRate)
open RootReturn (Data)
open ListSpine (Entry desc price variance Ready law children ceiling)
open FlagImage (Stage)

variable {m n H g a b grow h p k L rise slot : ℕ} {D : Data m n} {q δ : ℚ}
    {s z : State} {P : Program} {xs : children D}

/-- Information about the physical return ports. Register 146 contains
the frontier for the next forest, 167 holds the live child address and
184 has changed from the old movement count to the cache pointer. -/
theorem returned (r : Ready D H g a grow s xs z) (cur : H.size ≤ h) (growth : grow.size ≤ k) :
    let F := (z.mem 146).toNat
    H+14 ≤ F ∧ F ≤ ceiling D H g a grow ∧ F-H ≤ excess n grow ∧
    bits (z.mem 146) ≤ ceilingBits h n.size k ∧
    bits (z.mem 167) ≤ ceilingBits h n.size k ∧
    z.mem 168 = (xs.length : ℤ) ∧ z.mem 171 = (D.x : ℤ) ∧ z.mem 172 = (D.y : ℤ) ∧
    z.mem 181 = (CVPBase.Distance.denominator D.A D.t : ℤ) ∧ z.mem 184 = (a : ℤ) ∧
    Guest.Clean F z.mem := by
  obtain ⟨F,ch,lo,hi,_,_,feed⟩ := r.data
  have ptr : z.mem 146 = (F : ℤ) := feed.input.pointer
  have inside : ch ≤ F := (Nat.le_add_right ..).trans feed.layout.childEnd
  have size := (Nat.size_le_size hi).trans (ceiling_size D g a cur le_rfl growth)
  simp only [ptr,Int.toNat_natCast,feed.base,Setup.bits_nat]
  exact ⟨lo,hi,(Nat.sub_le_sub_right hi H).trans (ceiling_excess D H g a grow).2.1,
    size,(Nat.size_le_size inside).trans size,feed.count,feed.num,feed.den,
    feed.scale.trans (congrArg Nat.cast (Twice.inputDen_eq ..)),r.retained,feed.clean⟩

/-- A price inequality independent of the body implementation. -/
theorem Original.price_le (o : Original D q δ L) (entry : Entry D H g a s)
    (cur : H.size ≤ h) (pos : s.pc.size ≤ p) (growth : grow.size ≤ k)
    (allow : RiseLoop.cost (desc D H g a) AuxRequest.body slot (s.pc+285) ≤ rise) :
    price D H g a slot grow s.pc ≤ wireUnit L h p k + rise :=
  (o.bounds entry cur pos growth).price_le entry.full allow

/-- The public budget pays both fuel and elapsed time at the existing
placement. Every supported physical exit has a clean suffix starting
at the returned frontier, and continuation uses the unspent ticks. -/
theorem Original.run (o : Original D q δ L) (entry : Entry D H g a s)
    (cur : H.size ≤ h) (pos : s.pc.size ≤ p) (growth : grow.size ≤ k)
    (allow : RiseLoop.cost (desc D H g a) AuxRequest.body slot (s.pc+285) ≤ rise)
    (move : AuxRequest.Positioned) (budget : ListSpine.Budget D H g a slot grow P s)
    (site : Guest.Placed P s.pc (ListSpine.program s.pc)) :
    let T := wireUnit L h p k + rise
    price D H g a slot grow s.pc ≤ T ∧
    ∃ μ, Stage P s T (law D) (fun ys v => v.pc = s.pc+5459 ∧ Ready D H g a grow s ys v) μ ∧
      μ.map (fun e => RiseLoop.readRows (SpineLaw.rank D.A (variance D)) e.state.mem) = law D ∧
      (∀ e ∈ μ.support,
        let F := (e.state.mem 146).toNat
        H+14 ≤ F ∧ F-H ≤ excess n grow ∧ F.size ≤ ceilingBits h n.size k ∧
        Guest.Clean F e.state.mem ∧ e.ticks ≤ T ∧ e.state.time ≤ s.time+T) ∧
      ∀ N ≥ T, LinftySVP.Algorithm.run P N s =
        μ.bind fun e => LinftySVP.Algorithm.run P (N-e.ticks) e.state := by
  intro T
  have le := o.price_le entry cur pos growth allow
  obtain ⟨μ,path,read,resume⟩ := run_at move entry budget site le
  refine ⟨le,μ,path,read,?_,resume⟩
  intro e he F
  obtain ⟨⟨_,ready⟩,paid⟩ := path.post e he
  obtain ⟨lo,hi,additional,_,_,_,_,_,_,_,clean⟩ := returned ready cur growth
  exact ⟨lo,additional,(Nat.size_le_size hi).trans (ceiling_size D g a cur le_rfl growth),
    clean,path.segment.bounded e he,paid⟩

/-- Rates of the single public allowance and the two scalar space bounds.
A nonnegative rate for the traversal passes unchanged to the total. -/
theorem original_rates {h p k R : Cost} {ρ : ℝ}
    (cur : HasRate h 0) (pos : HasRate p 0) (growth : HasRate k 0)
    (nonneg : 0 ≤ ρ) (rise : HasRate R ρ) :
    let U := fun n L => wireUnit L (h n L) (p n L) (k n L)
    HasRate U 0 ∧
    HasRate (fun n L => ceilingBits (h n L) n.size (k n L)) 0 ∧
    HasRate (fun n _ => descentSpace n) 0 ∧
    HasRate (fun n L => U n L + R n L) ρ := by
  intro U
  have unit : HasRate U 0 := wireUnit_rate cur pos growth
  exact ⟨unit,ceilingBits_rate cur (LinkRate.addressBits_rate LinkRate.rank_rate) growth,
    descentSpace_rate,(unit.raise nonneg).add rise⟩

#print axioms returned
#print axioms Original.price_le
#print axioms Original.run
#print axioms original_rates

end CVPRelease.ListMeter
