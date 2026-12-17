import ExactCVP.ReleaseLayerPriceProjection

/-! # Installing the complete prefix without assumptions on destinations -/

namespace CVPRelease.LayerPrice

open LinftySVP.Algorithm (State Program Memory run instructionCost space)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open ForestArgs (Args)
open GramCore (Data Column)
open GramRebase (cache Represents)
open Spec (Basis Coeff)
open PickScan (Fraction)
open LayerTables (plan Context prefixCode prefixFee Handoff)

variable {m k g ch G w : ℕ} {x : Args} {p : Fraction} {Q : ℚ} {D : ℤ}
    {P : Program} {s z : State} {X : Data m (15*x.d+x.tail)} {y : Column m}
    {xs : List (Coeff (15*x.d+x.tail-k))}
    {A : Basis m (15*x.d+x.tail)} {t : Fin m → ℚ}

theorem Resident.feed (r : Resident x X y D g ch k xs p s) (tail : Guest.Clean x.f s.mem) :
    LayerScale.Feed x X y D g ch k xs p s :=
  ⟨r.valid,r.rank,r.cut,r.input,r.num,r.den,r.ambient,r.cols,r.atCut,r.count,r.scale,r.base,
    r.layout,r.packed,r.child,tail,r.live⟩

/-- The destination and all later memory can initially contain arbitrary
signed values. Only the optional clean-tail handoff uses cleanliness.
The continuation begins immediately after the copy to register 146. -/
theorem placed_dirty (h : Context x p G xs.length m k)
    (entry : Resident x X y D g ch k xs p s)
    (addr : s.mem 184 = (G:ℤ)) (cells : CacheRAM.Materialized G (cache D X y) s.mem)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (pos : 0 < Q) (eq : (p.num:ℚ)/p.den = Q)
    (b : Bounds x X y D g ch k G xs p s.pc w) (site : Guest.Placed P s.pc (prefixCode s.pc)) :
    let a := plan x p G xs.length m k h
    let fee := prefixFee x p X y D g ch k G xs h s.pc
    let T := (xs.length+1)*R w
    fee ≤ T ∧ a.next ≤ x.f + reserve w xs.length ∧
    ∃ z j W, PickRow.Charged W P text s z j fee fee (writes h) ∧
      Runs W text s.mem T (writes h) (fun u => u = z.mem) ∧
      PrefixIn text s.mem j (writes h) ∧ WritePrefix P s j (writes h) ∧
      SameOutside (writes h) s.mem z.mem ∧ j ≤ T ∧ run P j s = PMF.pure z ∧
      z.pc = s.pc+760 ∧ z.time ≤ s.time+T ∧ z.peak ≤ max s.peak (space s.mem+2*T) ∧
      Published x X y D k G xs p Q h z ∧
      (Guest.Clean x.f s.mem → Handoff x X y D k G xs p Q h s z) ∧
      ∀ i ≤ j, ∀ u ∈ (run P i s).support, ∀ q, 256 < q →
        (q < x.f ∨ a.next ≤ q) → u.mem q = s.mem q := by
  intro a fee T
  have le := prefix_le h b
  obtain ⟨z,segment,built⟩ := dirty_segment h entry addr cells rep full pos eq
  rw [← image_eq] at site
  obtain ⟨W,j,r⟩ := segment.install clean site
  have cnt := r.count.trans le
  refine ⟨le,(capacity h b.shape).2.2.1,z,j,W,r,r.toReturn.runs cnt rfl,
    r.written,r.stores,r.frame,cnt,r.returned,by rw [r.pc,size],
    r.cost.trans (Nat.add_le_add_left le _),r.peak.trans (max_le_max le_rfl
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 le) _)),built,?_,?_⟩
  · intro tail
    have spec : Contract s (prefixCode s.pc) 760 fee (Handoff x X y D k G xs p Q h s) :=
      fun _ loc => LayerTables.prefix_run h (entry.feed tail) addr cells rep full pos eq loc
    exact (match_return r.toReturn (image_eq _) size spec).1
  · intro i hi u hu q high away
    apply r.during hi hu
    rw [high_iff h high]
    exact fun hit => away.elim (not_lt.mpr hit.1) (not_le.mpr hit.2)

#print axioms placed_dirty
end CVPRelease.LayerPrice
