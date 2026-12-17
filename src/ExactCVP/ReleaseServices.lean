import ExactCVP.ReleasePrepared
import ExactCVP.ReleaseAdjacent
import ExactCVP.ReleaseTapeRAM

/-!
# Finite driver in terms of single decoded calls

Every invocation of a vote consists of individual decision calls.
A multiplier uses an explicit string of fair bits. The same basis
transformation and the same output convention serve every rank.
-/
namespace CVPRelease.Services
open CVPBase CVP.Parameters GDD.Prob
open Spec (Basis Coeff Nearest)

abbrev SVP (m : ℕ) (M : Type → Type) :=
  (r : ℕ) → Basis m r → M (Option (Coeff r))

abbrev ZWT (M : Type → Type) := (P : ℕ) → Walk.Query P → M Bool

variable {m n P : ℕ} {M : Type → Type} [Monad M] {α : Type}

def count (one : M Bool) : ℕ → M ℕ
  | 0 => pure 0
  | l+1 => count one l >>= fun a => Vote.addVote a <$> one

def vote (one : M Bool) (k : ℕ) : M Bool :=
  let l := Vote.repetitions k
  Vote.majority l <$> count one l

def visit (guest : ZWT M) (k : ℕ) : Walk.Tree P α → M α
  | .leaf a => pure a
  | .call q f => vote (guest P q) k >>= fun b => visit guest k (f b)

def blocks (bits : RecPlan.SupplyBits M) (guest : ZWT M) (n : ℕ) :
    DenseCoeff.Interpreter n M :=
  fun _ k e => bits e.bits >>= fun b => visit guest k (e.plan (NetTape.word b))

def after (bits : RecPlan.SupplyBits M) (get : SVP m M) (guest : ZWT M)
    (c : CVP.Parameters.Schedule) (t : Fin m → ℚ) (s : LLLState m n) : M (Coeff n) :=
  if Regime.main c n then
    Tiny.push s.change <$> GridSolve.program s.basis t bits c
      (fun Q => NetCall.unpack <$> get n Q) (blocks bits guest n)
  else
    pure ((Tiny.Request.mk s.basis t s.change).eval.getD (fun _ => 0))

noncomputable section
variable {S Z : FasterSVP.RAM.Program} {U : Cost} {T : ℕ → ℕ}
    {c : CVP.Parameters.Schedule} {ρ δ : ℝ} {A : Basis m n}

def oneSVP (S : FasterSVP.RAM.Program) (U : Cost) : SVP m PMF :=
  fun r Q => Decode.kernel S (Spec.svpBits Q) (U r (Spec.svpBits Q).length) r

def oneZWT (Z : FasterSVP.RAM.Program) (T : ℕ → ℕ) : ZWT PMF :=
  fun r q => Vote.trialBit Z (Signed.wire q) (T r)

theorem count_eq (p : PMF Bool) (l : ℕ) : count p l = Vote.counts p l := by
  induction l with
  | zero => rw [count, Vote.counts]; rfl
  | succ l ih => rw [count, Vote.counts, ih]; rfl

theorem visit_eq (Z : FasterSVP.RAM.Program) (T : ℕ → ℕ) (k : ℕ) (tree : Walk.Tree P α) :
    visit (oneZWT Z T) k tree = tree.eval (Signed.oracle Z T P k) := by
  induction tree with
  | leaf => rw [visit, Walk.Tree.eval]; rfl
  | call q f ih =>
    simp only [visit,vote,count_eq,Walk.Tree.eval,ih]
    rfl

theorem multiplier (L : ℕ) :
    (RecPlan.fair L).map NetTape.word = Walk.uniform (Nat.two_pow_pos L) := by
  let _ : Nonempty (Fin (Nat.pow 2 L)) := ⟨⟨0,Nat.two_pow_pos L⟩⟩
  have eq := Front.uniform_map _ (NetTape.word_bijective L)
  refine eq.trans ?_
  exact (TapeRAM.numberLaw_eq L).symm

theorem blocks_eq (Z : FasterSVP.RAM.Program) (T : ℕ → ℕ) (n : ℕ) :
    blocks RecPlan.fair (oneZWT Z T) n = DenseCoeff.interpret n Z T := by
  funext r k e
  rw [blocks, DenseCoeff.interpret, Walk.Experiment.eval, ← multiplier, PMF.bind_map]
  simp only [visit_eq]
  rfl

theorem main_eq (t : Fin m → ℚ) (s : LLLState m n) (valid : Regime.main c n = true) :
    after RecPlan.fair (oneSVP S U) (oneZWT Z T) c t s =
      (Prepared.law s.basis t c S Z U T).map (Tiny.push s.change) := by
  rw [after,ite_eq_left valid,blocks_eq]
  rfl

theorem failure_bound (n : ℕ) :
    (n : ℝ) * ((1:ℝ)/3)^(n+3) ≤ 1/27 := by
  have h : (n:ℝ) ≤ 3^n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le.trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) n)
  rw [pow_add]
  exact (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ (1/3)^n*(1/3)^3)).trans_eq
    (by rw [← mul_assoc, ← mul_pow]; norm_num)

theorem success (hs : Spec.ExactSVP S ρ) (fit : Fits c ρ δ)
    (hz : Signed.Calls Z T) (t : Fin m → ℚ) (s : LLLState m n)
    (rep : s.Represents A) (hu : |s.change.det| = 1) (small : IsSizeReduced s.basis)
    (optimal : Adjacent.ExactFlag s.basis) (ready : Projector.Ready s.basis n) :
    945/1024 ≤ eventProb (after RecPlan.fair (oneSVP S (Rect.cost hs)) (oneZWT Z T) c t s)
      {z | Nearest A t z} := by
  by_cases admit : Regime.main c n = true
  · rw [main_eq t s admit,eventProb_map]
    refine (Prepared.success s.basis t hs fit (Regime.runs_iff.mp admit) ready hz).trans
      (eventProb_mono _ ?_)
    exact fun z near => (Tiny.nearest_push_iff t rep.coordinates hu z).mpr near
  · let q := Tiny.Request.mk s.basis t s.change
    obtain ⟨z,eq,best⟩ := (q.solution rep.independent
      (Adjacent.checked s.basis optimal small) rep.coordinates hu).2.2
    rw [after,ite_eq_right admit,eq]
    change (945:ℝ)/1024 ≤ eventProb (PMF.pure z) _
    rw [eventProb,PMF.toOuterMeasure_pure_apply,ite_eq_left (show z ∈ {w | Nearest A t w} from best)]
    norm_num

end
#print axioms count
#print axioms visit
#print axioms blocks
#print axioms after
#print axioms success
end CVPRelease.Services
