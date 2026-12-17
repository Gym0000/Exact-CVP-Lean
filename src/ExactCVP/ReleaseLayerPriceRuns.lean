import ExactCVP.ReleaseLayerPriceDirty

/-! # Structured execution of the old-frontier prefix -/

namespace CVPRelease.LayerPrice

open LinftySVP.Algorithm (State)
open RSA.RAM.Lib.Compose (Runs)
open ForestArgs (Args)
open GramCore (Data Column)
open GramRebase (cache Represents)
open PickScan (Fraction)
open Spec (Basis Coeff)
open LayerTables (Context prefixCode prefixFee Handoff)
open LayerScale (Feed)

variable {m k g ch G : ℕ} {x : Args} {p : Fraction} {D : ℤ} {Q : ℚ}
    {s : State} {X : Data m (15*x.d+x.tail)} {y : Column m}
    {xs : List (Coeff (15*x.d+x.tail-k))}
    {A : Basis m (15*x.d+x.tail)} {t : Fin m → ℚ}

/-- A single deterministic return and exact fuel chosen before the host.
The reported charge is the sum of the prices in the existing implementation. -/
theorem execution (h : Context x p G xs.length m k) (entry : Feed x X y D g ch k xs p s)
    (addr : s.mem 184 = (G:ℤ)) (cells : CacheRAM.Materialized G (cache D X y) s.mem)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (pos : 0 < Q) (eq : (p.num:ℚ)/p.den = Q) :
    let fee := prefixFee x p X y D g ch k G xs h s.pc
    ∃ W z j, Handoff x X y D k G xs p Q h s z ∧ Published x X y D k G xs p Q h z ∧
      z.pc = s.pc+760 ∧
      Runs W text s.mem j (writes h) (fun u => u = z.mem) ∧
      ∀ P, Guest.Placed P s.pc (prefixCode s.pc) →
        PickRow.Charged W P text s z j fee fee (writes h) := by
  intro fee
  have spec : Contract s (prefixCode s.pc) 760 fee (Handoff x X y D k G xs p Q h s) :=
    fun _ site => LayerTables.prefix_run h entry addr cells rep full pos eq site
  obtain ⟨z,path,built⟩ := dirty_segment h (resident entry) addr cells rep full pos eq
  obtain ⟨W,j,r⟩ := path.path
  obtain ⟨out,cost,time⟩ := match_return r (image_eq _) size spec
  refine ⟨W,z,j,out,built,by rw [r.pc,size],r.runs le_rfl rfl,?_⟩
  intro P site
  rw [← image_eq] at site
  exact charged r clean cost time site

#print axioms execution
end CVPRelease.LayerPrice
