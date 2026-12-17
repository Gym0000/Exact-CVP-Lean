import ExactCVP.ReleaseNativeArm

/-! # The actual terminal bit law and sparse-space accounting -/
namespace CVPRelease.Native
open CVP.Parameters (Cost Schedule HasRate withSpace)
open LinftySVP.Algorithm (Program State init loadBits execute EveryExecution)
open Spec (Basis Coeff cvpBits answer Stores Nearest)
open LargeGate (Main link Realizes envelope)
open CVPRelease.Flow (Exit)
open FlagImage (Stage)
open GDD.Prob (eventProb)
open scoped ENNReal

def work (big : Main) (c : Schedule) (S Z : Program) (U hi F : Cost) : Cost :=
  fun n L => GreedyMachine.fee c S U n L + cost big c S Z hi F n L +
    ExitFields.overhead L (ReturnGate.fields (envelope c F) n L) (writePC big c S Z)

variable {big : Main} {c : Schedule} {H S Z : Program} {U hi F : Cost} {T : ℕ → ℕ}
    {m n b B : ℕ} {A : Basis m n} {t : Fin m → ℚ} {ρ : ℝ}

theorem joint (full : LinearIndependent ℚ A.col) (t : Fin m → ℚ)
    (hc : 100000 ≤ c.q) (hs : Spec.ExactSVP S ρ)
    (h : Regime.main c n = true → Realizes big c S Z (Rect.cost hs) T hi F) :
    let L := (cvpBits A t).length
    let P := link big c S Z
    let start := init (loadBits (cvpBits A t))
    let b := work big c S Z (Rect.cost hs) hi F n L
    ∃ μ ν, PublicCopy.Joint P start b PublicCopy.writeDuration μ ν ∧
      μ.map Exit.value = (Driver.law c S Z (Rect.cost hs) T A t).map some := by
  intro L P start b
  obtain ⟨μ,phase⟩ := prefixRun big Z full t hc hs
  let q := fun x : Greedy.Tapes n => Services.after RecPlan.fair (Services.oneSVP S (Rect.cost hs))
    (Services.oneZWT Z T) c t (Greedy.replay A x n)
  let post := delivered (n:=n) (writePC big c S Z) L (ReturnGate.fields (envelope c F) n L)
  have seq (z) (hz : z ∈ μ.support) (ready : GreedyMachine.Handed c S A t z.value z.state) :
      ∃ ν, Stage P z.state (cost big c S Z hi F n L) (q z.value) post ν := by
    have member : z.value ∈ (Greedy.history A (Driver.rounds n) S (Rect.cost hs) n).support := by
      rw [← phase.law]
      exact (PMF.mem_support_map_iff ..).mpr ⟨_,hz,rfl⟩
    exact continuation full member ready h
  obtain ⟨ν,done⟩ := phase.follow q seq
  have ready : ExitFields.BodyRun c (body big c S Z) start L
      (GreedyMachine.fee c S (Rect.cost hs) n L + cost big c S Z hi F n L)
      (ReturnGate.fields (envelope c F) n L) (Driver.law c S Z (Rect.cost hs) T A t) ν := by
    refine ⟨done.segment,done.law.trans FlagImage.transition.symm,?_⟩
    intro z hz
    obtain ⟨⟨row,pc⟩,time⟩ := done.post z hz
    exact ⟨⟨row.live,row.buffer⟩,pc,time⟩
  obtain ⟨r,act⟩ := ExitFields.refine_run full t ready
  have exits (x) (hx : x ∈ r.support) : PublicCopy.ArrayEntry P b x := by
    obtain ⟨pc,live,w,p,ok,paid⟩ := act.all x hx
    have bound : x.state.time + PublicCopy.writebackBound w x.state.pc
        (Assembly.writeback x.value).length ≤ 0+b := paid
    rw [Nat.zero_add] at bound
    exact ⟨live,by rw [pc]; exact (Ports.suffix c (body big c S Z)).2,w,p,ok,
      (Nat.add_le_add_left (PublicCopy.total_poly (y:=x.value) (w:=w)
        ok.fits x.state.pc) _).trans bound⟩
  obtain ⟨z,out⟩ := PublicCopy.writeback_joint (act.machine.weaken (Nat.le_succ b)) exits
  exact ⟨r,z,out,act.result⟩

/-- The public output always encodes a coefficient row. Every event on
that row has the probability of the same event under the finite driver. -/
structure Observed (H : Program) (A : Basis m n) (t : Fin m → ℚ) (B : ℕ)
    (law : PMF (Coeff n)) : Prop where
  all : EveryExecution H (cvpBits A t) (B+1) B B (fun v => ∃ z : Coeff n, Stores v (answer z))
  mass : ∀ E : Set (Coeff n), eventProb (execute H (cvpBits A t) (B+1))
    {s | ∃ z ∈ E, Stores s.mem (answer z)} = eventProb law E

theorem observe {law : PMF (Coeff n)} {μ ν}
    (j : PublicCopy.Joint H (init (loadBits (cvpBits A t))) b PublicCopy.writeDuration μ ν)
    (eq : μ.map Exit.value = law.map some)
    (bound : B = 3*((cvpBits A t).length+1)^2 + (b+b)) :
    Observed H A t B law := by
  have enough : b+1 ≤ B+1 := by omega
  have path : execute H (cvpBits A t) (B+1) = ν.map Exit.state := j.law enough
  constructor
  · intro y hy
    have peak := LinftySVP.Algorithm.peak_le_input_plus_twice_time H (B+1) (loadBits (cvpBits A t)) y hy
    have size := LinftySVP.Algorithm.space_loadBits_le (cvpBits A t)
    rw [path] at hy
    obtain ⟨u,hu,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    obtain ⟨halt,dt,ans⟩ := j.allPaths u hu
    have visible : u.value ∈ (law.map some).support := by
      rw [← eq,← j.marginal]
      exact (PMF.mem_support_map_iff ..).mpr ⟨u,hu,rfl⟩
    obtain ⟨z,_,hz⟩ := (PMF.mem_support_map_iff ..).mp visible
    rw [← hz] at ans
    exact ⟨halt,dt.trans (by omega),by omega,z,ans⟩
  · intro E
    have h := j.observation_mass enough (some '' E)
    have events : {s : State | ∃ y ∈ some '' E, Stores s.mem (Assembly.writeback y)} =
        {s | ∃ z ∈ E, Stores s.mem (answer z)} := by
      ext s
      constructor
      · rintro ⟨_,⟨z,mem,rfl⟩,out⟩; exact ⟨z,mem,out⟩
      · rintro ⟨z,mem,out⟩; exact ⟨some z,⟨z,mem,rfl⟩,out⟩
    rw [events] at h
    have second : μ.toOuterMeasure {x | x.value ∈ some '' E} = law.toOuterMeasure E := by
      change μ.toOuterMeasure (Exit.value ⁻¹' (some '' E)) = _
      rw [← PMF.toOuterMeasure_map_apply,eq,PMF.toOuterMeasure_map_apply,
        Set.preimage_image_eq _ (Option.some_injective _)]
    exact congrArg ENNReal.toReal (h.trans second)

theorem physical (full : LinearIndependent ℚ A.col) (t : Fin m → ℚ)
    (hc : 100000 ≤ c.q) (hs : Spec.ExactSVP S ρ)
    (h : Regime.main c n = true → Realizes big c S Z (Rect.cost hs) T hi F) :
    Observed (link big c S Z) A t
      (withSpace (work big c S Z (Rect.cost hs) hi F) n (cvpBits A t).length)
      (Driver.law c S Z (Rect.cost hs) T A t) := by
  obtain ⟨_,_,j,eq⟩ := joint full t hc hs h
  exact observe j eq rfl

#print axioms joint
#print axioms observe
#print axioms physical
end CVPRelease.Native
