import ExactCVP.ReleaseLayerPriceRuns

/-! # The scalar bound on the live, placed machine path -/

namespace CVPRelease.LayerPrice

open LinftySVP.Algorithm (Program State Memory bits run instructionCost space)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open ForestArgs (Args)
open GramCore (Data Column)
open GramRebase (cache Represents)
open PickScan (Fraction)
open Spec (Basis Coeff)
open LayerTables (Context plan prefixCode prefixFee Handoff)
open LayerScale (Feed)

variable {w m k g ch G : ℕ} {x : Args} {p : Fraction} {D : ℤ} {Q : ℚ}
    {P : Program} {s z : State} {X : Data m (15*x.d+x.tail)} {y : Column m}
    {xs : List (Coeff (15*x.d+x.tail-k))}
    {A : Basis m (15*x.d+x.tail)} {t : Fin m → ℚ}

private theorem contains {base i : ℕ} {code : Program}
    (site : Guest.Placed P base code) (hi : i < code.length) : base+i < P.length := by
  have seen := site i hi
  by_contra! short
  rw [List.getElem?_eq_none short, List.getElem?_eq_getElem hi] at seen
  contradiction

/-- Consumers with only a host length estimate can discharge the PC
hypothesis. A long continuation contributes nothing to the price. -/
theorem pc_le (site : Guest.Placed P s.pc (prefixCode s.pc)) :
    s.pc+760 ≤ P.length := by
  have last : 759 < (prefixCode s.pc).length := by rw [LayerTables.prefix_length]; decide
  exact contains site last

theorem pc_bits (site : Guest.Placed P s.pc (prefixCode s.pc)) (hp : P.length.size ≤ w) :
    s.pc.size ≤ w :=
  (Nat.size_le_size ((Nat.le_add_right ..).trans (pc_le site))).trans hp

/-- A result at one arbitrary placement. All fields concern the same run. -/
structure Placed (P : Program) (s z : State) (j w : ℕ) (x : Args)
    (X : Data m (15*x.d+x.tail)) (y : Column m) (D : ℤ) (g ch k G : ℕ)
    (xs : List (Coeff (15*x.d+x.tail-k))) (p : Fraction) (Q : ℚ)
    (h : Context x p G xs.length m k) : Prop where
  paid : ∃ W, PickRow.Charged W P text s z j
    (prefixFee x p X y D g ch k G xs h s.pc) (prefixFee x p X y D g ch k G xs h s.pc) (writes h)
  price : prefixFee x p X y D g ch k G xs h s.pc ≤ (xs.length+1)*R w
  pc : z.pc = s.pc+760
  handoff : Handoff x X y D k G xs p Q h s z
  published : Published x X y D k G xs p Q h z
  capacity : (plan x p G xs.length m k h).next ≤ x.f + reserve w xs.length

theorem placed (h : Context x p G xs.length m k) (entry : Feed x X y D g ch k xs p s)
    (addr : s.mem 184 = (G:ℤ)) (cells : CacheRAM.Materialized G (cache D X y) s.mem)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (pos : 0 < Q) (eq : (p.num:ℚ)/p.den = Q)
    (b : Bounds x X y D g ch k G xs p s.pc w) (site : Guest.Placed P s.pc (prefixCode s.pc)) :
    ∃ z j, Placed P s z j w x X y D g ch k G xs p Q h := by
  obtain ⟨W,z,j,out,built,pc,_,hosts⟩ := execution h entry addr cells rep full pos eq
  exact ⟨z,j,⟨W,hosts P site⟩,prefix_le h b,pc,out,built,(capacity h b.shape).2.2.1⟩

namespace Placed
variable {j : ℕ} {h : Context x p G xs.length m k}
    (e : Placed P s z j w x X y D g ch k G xs p Q h)
include e

theorem local_run : FlagImage.Local P s z ((xs.length+1)*R w) := by
  obtain ⟨_,r⟩ := e.paid
  exact ⟨⟨j,r.count.trans e.price,r.returned⟩,r.cost.trans (Nat.add_le_add_left e.price _),r.live⟩

theorem ports :
    let a := plan x p G xs.length m k h
    z.mem 113 = (a.next:ℤ) ∧ z.mem 146 = (a.next:ℤ) ∧ z.mem 150 = (xs.length:ℤ) ∧
      Guest.Clean a.next z.mem ∧ a.next = x.f + increment m (15*x.d+x.tail) k xs.length ∧
      a.next ≤ x.f + (xs.length+1)*S w := by
  exact ⟨e.published.next,e.published.free,e.published.count,e.handoff.clean,next_eq h,
    e.capacity.trans (Nat.add_le_add_left (reserve_le ..) _)⟩

theorem high_frame {i : ℕ} (hi : i ≤ j) {u : State} (hu : u ∈ (run P i s).support)
    {q : ℕ} (high : 256 < q)
    (away : q < x.f ∨ (plan x p G xs.length m k h).next ≤ q) :
    u.mem q = s.mem q := by
  obtain ⟨_,r⟩ := e.paid
  exact r.during hi hu q (by rw [high_iff h high]; omega)

theorem resources :
    let T := (xs.length+1)*R w
    (∃ W, Runs W text s.mem T (writes h) (fun u => u = z.mem)) ∧
      PrefixIn text s.mem j (writes h) ∧ WritePrefix P s j (writes h) ∧
      SameOutside (writes h) s.mem z.mem ∧ TapeRAM.PrefixSafe P s j T (writes h) ∧
      j ≤ T ∧ run P j s = PMF.pure z ∧ z.halted = false ∧ z.time ≤ s.time + T ∧
      z.peak ≤ max s.peak (space s.mem + 2*T) ∧
      (∃ states ops, GaussRAM.PriceTrace P s z j states ops ∧
        z.time = s.time + ∑ i ∈ Finset.range j, instructionCost (states i).mem (ops i)) ∧
      ∀ extra, run P (j+extra) s = run P extra z := by
  intro T
  obtain ⟨W,r⟩ := e.paid
  have cnt := r.count.trans e.price
  have price := e.price
  refine ⟨⟨W,r.toReturn.runs cnt rfl⟩,r.written,r.stores,r.frame,?_,cnt,r.returned,r.live,
    e.local_run.time,r.peak.trans (max_le_max le_rfl
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 price) _)),r.trace,r.resume⟩
  intro i hi u hu
  obtain ⟨live,fr,time,peak,used⟩ := EndLeaf.prefix_safe r i hi u hu
  have growth := Nat.add_le_add_left (Nat.mul_le_mul_left 2 price) (TapeRAM.baseline s)
  exact ⟨live,fr,time.trans (Nat.add_le_add_left price _),peak.trans growth,used.trans growth⟩

end Placed

#print axioms pc_le
#print axioms placed
#print axioms Placed.ports
#print axioms Placed.high_frame
#print axioms Placed.resources
end CVPRelease.LayerPrice
