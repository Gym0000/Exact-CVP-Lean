import ExactCVP.ReleaseColumnRAM
import ExactCVP.ReleaseResidentGoal
import ExactCVP.ReleaseGramActual

/-!
# Public entry with both layouts of the cleared matrix

Use a single image with a fixed 261-instruction prologue. Code that
follows it sees both row and column arrays, the target, the denominator
and a clean tail. The remaining task is the computation on those data.
-/
namespace CVPRelease.ColumnGate
open CVP.Parameters CVPRelease.Flow
open LinftySVP.Algorithm (Program State WellFormed)
open LinftySVP.Algorithm.Structured (At)
open Spec (Basis cvpBits)

def prepend (rest : Spec.Builder) : Spec.Builder :=
  fun c S Z => ColumnRAM.code 192 ++ rest c S Z

def link (rest : Spec.Builder) := Ports.link (prepend rest)

theorem length (rest : Spec.Builder) (c : CVP.Parameters.Schedule) (S Z : Program) :
    (link rest c S Z).length = 381 + (rest c S Z).length := by
  rw [link,Ports.link,Ports.length,prepend,List.length_append,ColumnRAM.code_length]
  omega

variable {m n p q : ℕ} {c : CVP.Parameters.Schedule} {S Z P : Program}
    {ρ δ : ℝ} {T : ℕ → ℕ} {v z : State} {B : Basis m n} {t : Fin m → ℚ}
    {rest : Spec.Builder}

structure Ready (c : CVP.Parameters.Schedule) (B : Basis m n) (t : Fin m → ℚ) (z : State) : Prop where
  pc : z.pc = 261
  live : z.halted = false
  well : WellFormed z
  array : ∃ before,
    let p := SafeStart.free (cvpBits B t).length m n
    ColumnRAM.Result c B t before p (p+(m*n+m)) z.mem

theorem materialized (h : Ready c B t z) :
    let p := SafeStart.free (cvpBits B t).length m n
    let q := p+(m*n+m)
    DenomRAM.Prepared B t p z.mem ∧
    GramRAM.Packed z.mem q (GramScale.columns B t) (GramScale.rhs B t) ∧
    GramRAM.Small (cvpBits B t).length (GramScale.columns B t) (GramScale.rhs B t) ∧
    Guest.Clean (q+(m*n+m)) z.mem ∧
    z.mem 217 = ((q+(m*n+m):ℕ):ℤ) := by
  obtain ⟨_,out⟩ := h.array
  exact ⟨out.prepared,GramRAM.packed_iff.mpr ⟨out.columns,out.rhs⟩,
    GramActual.cleared out.prepared,out.clean,out.pointers.next⟩

/-- The remaining obligation explicitly starts at 261 in the final host. -/
def Remainder (rest : Spec.Builder) (c : CVP.Parameters.Schedule) (S Z : Program)
    {ρ : ℝ} (hs : Spec.ExactSVP S ρ) (T : ℕ → ℕ) : Prop :=
  ∃ b f : Cost, HasRate b (1-alpha c) ∧ HasRate f 0 ∧
    ∀ m n, ∀ A : Basis m n, ∀ y : Fin m → ℚ, LinearIndependent ℚ A.col →
    ∀ z, Ready c A y z → At (link rest c S Z) z.pc (rest c S Z) →
    let L := (cvpBits A y).length
    ∃ μ, ExitFields.BodyRun c (prepend rest c S Z) z L (b n L) (f n L)
      (Driver.law c S Z (Rect.cost hs) T A y) μ

theorem push (fit : Fits c ρ δ) {hs : Spec.ExactSVP S ρ}
    (task : Remainder rest c S Z hs T) :
    ResidentGoal.Required (prepend rest) c S Z hs T := by
  obtain ⟨b,f,hb,hf,act⟩ := task
  refine ⟨fun n L => ColumnRAM.fee L+b n L, f,
    (ColumnRAM.fee_rate.raise (sub_nonneg.mpr fit.alpha_lt_one.le)).add hb,hf,?_⟩
  intro m n A y full v loaded atCode L
  change At (link rest c S Z) v.pc (ColumnRAM.code 192 ++ rest c S Z) at atCode
  rw [loaded.pc] at atCode
  obtain ⟨z,hz,pc,live,well⟩ := ColumnRAM.loaded_placed loaded atCode.left
  have right := atCode.right
  rw [ColumnRAM.code_length,show 192+69 = 261 from rfl,← pc] at right
  have start : Ready c A y z := by
    refine ⟨pc,live,well,v.mem,?_⟩
    have out := hz.result
    rw [loaded.ready.firstFree,Int.toNat_natCast] at out
    exact out
  obtain ⟨μ,done⟩ := act m n A y full z start right
  refine ⟨_,hz.prepend done.run,?_,?_⟩
  · rw [PMF.map_comp]
    exact done.marginal
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
    obtain ⟨row,finish,dt⟩ := done.returns x hx
    exact ⟨⟨row.live,row.buffer⟩,finish,dt.trans ((Nat.add_le_add_right (hz.time_public loaded.pc) _).trans_eq
      (Nat.add_assoc ..))⟩

theorem quantitative
    (work : ∀ {c : CVP.Parameters.Schedule} {S Z : Program} {ρ δ : ℝ},
      Fits c ρ δ → ∀ hs : Spec.ExactSVP S ρ, Spec.Triangle Z δ →
        ∀ T K, 0 < (K:ℕ) → (∀ P : ℕ, 2 ≤ P → ((T P:ℕ):ℝ) ≤ K * (P:ℝ)^((3:ℝ)-δ)) →
          Signed.Calls Z T → Remainder rest c S Z hs T) :
    Public.QuantitativeReduction (link rest) := by
  apply ResidentGoal.quantitative
  intro c S Z ρ δ fit hs hz T K hK rate calls
  exact push fit (work fit hs hz T K hK rate calls)

#print axioms prepend
#print axioms link
#print axioms quantitative
end CVPRelease.ColumnGate
