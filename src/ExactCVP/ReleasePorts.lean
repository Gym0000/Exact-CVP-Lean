import ExactCVP.ReleaseDriver
import ExactCVP.ReleaseSafeStart
import ExactCVP.ReleasePublicCopy
import ExactCVP.ReleasePublic

/-!
# Public bit strings at both ends of the finite driver

The remaining body obligation starts at a concrete live PC with a copied
input and ends at the resident coefficient array. In particular it does
not ask for a probability of finding a nearest lattice point, a charged
terminal PMF, or public input and output hardware.
-/
namespace CVPRelease.Ports
open LinftySVP.Algorithm (Program State init loadBits WellFormed run)
open LinftySVP.Algorithm.Structured (At)
open LinftySVP.Layered.Main (Window)
open Spec (Basis Coeff cvpBits Nearest)
open CVP.Parameters CVPRelease.Flow
open scoped ENNReal

def image (c : CVP.Parameters.Schedule) (body : Program) : Program :=
  SafeStart.fixed c ++ (body ++ PublicCopy.writebackCode (192+body.length))

def link (body : Spec.Builder) : Spec.Builder := fun c S Z => image c (body c S Z)

theorem length (c : CVP.Parameters.Schedule) (body : Program) :
    (image c body).length = 312+body.length := by
  rw [image,List.length_append,List.length_append,SafeStart.fixed_length,PublicCopy.writeback_length]
  omega

variable {c : CVP.Parameters.Schedule} {m n : ℕ} {body H S Z : Program}
    {v : State} {A : Basis m n} {t : Fin m → ℚ} {b : ℕ}

theorem suffix (c : CVP.Parameters.Schedule) (body : Program) :
    At (image c body) 192 body ∧
    At (image c body) (192+body.length) (PublicCopy.writebackCode (192+body.length)) := by
  have h := (At.self (image c body)).right
  rw [SafeStart.fixed_length,Nat.zero_add] at h
  exact ⟨h.left,h.right⟩

/-- The input at PC 192 is physically supplied by the same host. -/
structure Loaded (c : CVP.Parameters.Schedule) (A : Basis m n) (t : Fin m → ℚ) (v : State) : Prop where
  pc : v.pc = 192
  live : v.halted = false
  well : WellFormed v
  ready : SafeStart.Ready c A t v.mem
  pointers : SafeStart.Pointers (cvpBits A t).length m n (SafeStart.initialWidth c n) v.mem

def front (c : CVP.Parameters.Schedule) (L : ℕ) := SafeStart.budget c 192 L

theorem load (c : CVP.Parameters.Schedule) (body : Program) (A : Basis m n) (t : Fin m → ℚ)
    (q : 0 < n → 100000 ≤ c.q) :
    ∃ k v, run (image c body) k (init (loadBits (cvpBits A t))) = PMF.pure v ∧
      k ≤ front c (cvpBits A t).length ∧ v.time ≤ front c (cvpBits A t).length ∧
      Loaded c A t v := by
  obtain ⟨_,v,_,_,_,_,_,law,pc,live,_,ready,ptrs,tick,time,space,_,_⟩ :=
    SafeStart.fixed_run (body ++ PublicCopy.writebackCode (192+body.length)) A t q
  refine ⟨_,v,law,?_,?_,pc,live,space,ready,ptrs⟩
  · let L := (cvpBits A t).length
    have low := SafeStart.scale_le c 192 L
    have wid : L+1 ≤ (SafeStart.scale c 192 L)^3 := low.trans
      (Nat.le_self_pow (by decide : 3 ≠ 0) _)
    refine tick.trans ?_
    change 30*L+122 ≤ 320003 * (SafeStart.scale c 192 L)^3
    omega
  · exact time.trans (Nat.mul_le_mul_right _ (by decide : 160000 ≤ 320003))

/-- The caller must pay on every path, including arbitrary solver errors.
No correct-answer predicate occurs in the physical refinement contract. -/
structure Refines (c : CVP.Parameters.Schedule) (body : Program) (v : State)
    (b : ℕ) (law : PMF (Coeff n)) (μ : PMF (PublicCopy.Return n)) : Prop where
  machine : Segment (image c body) v b μ
  result : μ.map Exit.value = law.map some
  all : ∀ x ∈ μ.support, x.state.pc = 192+body.length ∧ x.state.halted = false ∧
    ∃ w : Window, ∃ p, PublicCopy.Ready w x.state.mem p x.value ∧
      x.state.time + PublicCopy.writebackBound w x.state.pc (Assembly.writeback x.value).length ≤
        v.time + b

noncomputable section
variable {μ : PMF (PublicCopy.Return n)} {ν : PMF (Coeff n)}

theorem mass (eq : μ.map Exit.value = ν.map some)
    (good : 455/512 ≤ GDD.Prob.eventProb ν {z | Nearest A t z}) (k : ℕ) :
    PublicCopy.NearestMass A t (μ.map (Exit.after k)) := by
  let E : Set (Option (Coeff n)) := {y | ∃ z, y = some z ∧ Nearest A t z}
  have push : (μ.map (Exit.after k)).map Exit.value = ν.map some := by
    rw [PMF.map_comp]; exact eq
  change (2:ℝ≥0∞)/3 ≤ (μ.map (Exit.after k)).toOuterMeasure (Exit.value ⁻¹' E)
  rw [← PMF.toOuterMeasure_map_apply,push,PMF.toOuterMeasure_map_apply]
  have e : some ⁻¹' E = {z | Nearest A t z} := by ext; simp [E]
  rw [e, ← ENNReal.toReal_le_toReal (by finiteness) (GDD.Prob.outerMeasure_ne_top _ _)]
  simpa only [GDD.Prob.eventProb,ENNReal.toReal_div, ENNReal.toReal_ofNat] using
    (le_trans (by norm_num : (2:ℝ)/3 ≤ 455/512) good)

theorem finish {k : ℕ}
    (initial : run (image c body) k (init (loadBits (cvpBits A t))) = PMF.pure v)
    (hk : k ≤ front c (cvpBits A t).length) (hv : v.time ≤ front c (cvpBits A t).length)
    (work : Refines c body v b ν μ)
    (good : 455/512 ≤ GDD.Prob.eventProb ν {z | Nearest A t z}) :
    ∃ out, Assembly.Terminal (image c body) A t (front c (cvpBits A t).length + b) out := by
  have pre := (work.machine.prepend initial).weaken (B := front c (cvpBits A t).length + b + 1)
    (by omega)
  have here := (suffix c body).2
  have entries : ∀ y ∈ (μ.map (Exit.after k)).support,
      PublicCopy.ArrayEntry (image c body) (front c (cvpBits A t).length + b) y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    obtain ⟨loc,live,w,p,runtime,paid⟩ := work.all x hx
    refine ⟨live,?_,w,p,runtime,?_⟩
    · simp only [Exit.after,loc]; exact here
    · exact (Nat.add_le_add_left (PublicCopy.total_poly (y := x.value) (w := w)
        runtime.fits x.state.pc) _).trans (paid.trans (Nat.add_le_add_right hv b))
  obtain ⟨out,f⟩ := PublicCopy.writeback_terminal pre entries (mass work.result good k)
  exact ⟨out,f.terminal⟩

end
end CVPRelease.Ports
