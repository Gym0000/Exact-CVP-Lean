import ExactCVP.ReleaseRisePriceAccess

/-! # Fixed polynomial factors and a linear bound on the moving address width -/

namespace CVPRelease.RisePrice

open RiseLoop
open LinftySVP.Algorithm (State Program)
open CVP.Parameters (Cost HasRate Schedule Fits cold hot alpha gamma)
open SpineBudget (rowLimit)
open SpineLaw (Table)
open CVPRelease.Flow (Exit)

variable {m n d b k r unit g : ℕ} {x : Input m n} {P body : Program} {entry : State}
  {μ : PMF (Exit Table)} {e : Exit Table} {B : Cost} {c : Schedule} {ρ δ : ℝ}

def factor (k r b : ℕ) := k * Nat.pow (b+1) r

def atWidth (B : Cost) (k r : ℕ) : Cost := fun n L => factor k r (B n L)

def timeFactor (k r b : ℕ) := (factor k r b + 1)*poly b

/-- An affine bound for fixed k and r. It does not take the incoming
cursor, the slot price, the growth, or even their bit lengths as arguments. -/
def cursorWidth (k r b : ℕ) := 11*b + 14 + k + r*(b+1)

theorem factor_rate (hb : HasRate B 0) (k r : ℕ) : HasRate (atWidth B k r) 0 :=
  SpineBudget.polynomial_rate hb k r

theorem scheduled_polynomial (fit : Fits c ρ δ) (hb : HasRate B 0) (a t k r : ℕ) :
    Rates (cold c) B (atWidth B a t) (atWidth B k r) (alpha c) ∧
    Rates (hot c) B (atWidth B a t) (atWidth B k r) (gamma c) :=
  scheduled fit hb (factor_rate hb a t) (factor_rate hb k r)

theorem scheduled_public (fit : Fits c ρ δ) (a t k r : ℕ) :
    let B : Cost := fun _ L => InputBounds.W L
    Rates (cold c) B (atWidth B a t) (atWidth B k r) (alpha c) ∧
    Rates (hot c) B (atWidth B a t) (atWidth B k r) (gamma c) :=
  scheduled_polynomial fit InputBounds.W_rate a t k r

theorem factor_size (k r b : ℕ) : (factor k r b).size ≤ k + (1 + r*(b+1)) := by
  apply ScalarBounds.size_mul (Setup.size_self _)
  induction r with
  | zero => exact (show Nat.size 1 ≤ 1 by decide).trans (Nat.le_add_right ..)
  | succ r ih =>
    rw [Nat.pow_eq,pow_succ, Nat.succ_mul, ← Nat.add_assoc]
    exact ScalarBounds.size_mul ih (Setup.size_self _)

theorem growth_bits (hn : n ≤ b) (hg : g ≤ (rowLimit n d+1)*factor k r b) :
    addrBits b g.size ≤ cursorWidth k r b := by
  have size := ScalarBounds.size_add (rowLimit_size n d)
    ((show Nat.size 1 ≤ 1 by decide).trans (by omega))
  have := (Nat.size_le_size hg).trans (ScalarBounds.size_mul size (factor_size k r b))
  unfold addrBits cursorWidth
  omega

theorem cost_factor (hu : unit ≤ (rowLimit n d+1)*factor k r b) :
    (unit+1)*poly b ≤ (rowLimit n d+1)*timeFactor k r b := by
  rw [timeFactor,← Nat.mul_assoc,Nat.mul_add,Nat.mul_one]
  exact Nat.mul_le_mul_right _ (by omega)

theorem Priced.polynomial {a t : ℕ} (p : Priced x P body entry d b unit g μ)
    (hu : unit ≤ (rowLimit n d+1)*factor a t b)
    (hg : g ≤ (rowLimit n d+1)*factor k r b) (he : e ∈ μ.support) :
    RiseLoop.cost x body unit entry.pc ≤ (rowLimit n d+1)*timeFactor a t b ∧
    e.state.time ≤ entry.time + (rowLimit n d+1)*timeFactor a t b ∧
    free e.state.mem ≤ x.firstFree + (rowLimit n d+1)*(n*factor k r b) ∧
    (free e.state.mem).size ≤ cursorWidth k r b ∧
    ∀ j (hj : j+1 < x.frames.length) xs u, Request x P entry unit j hj xs u →
      free u.mem ≤ x.firstFree + n*g →
      Active x d b g j hj xs u ∧ (free u.mem).size ≤ cursorWidth k r b ∧
      ∀ i, (160 ≤ i ∧ i ≤ 168) ∨ (170 ≤ i ∧ i ≤ 179) ∨ i = 205 ∨ i = 217 ∨ i = 218 →
        ScalarBounds.signedBits (u.mem i) ≤ wordBits b + cursorWidth k r b + 1 := by
  have out := p.receipt he
  have cost := cost_factor hu
  have bound := growth_bits p.inputs.bounds.rank hg
  refine ⟨p.cost.trans cost,out.time.trans (Nat.add_le_add_left cost _),?_,
    (out.widths.addresses _ le_rfl).trans bound,?_⟩
  · rw [Nat.mul_left_comm (rowLimit n d+1) n]
    exact out.limit.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hg) _)
  · intro j hj xs u req le
    have a := active p.inputs req le
    refine ⟨a,(a.widths.addresses _ le_rfl).trans bound,?_⟩
    intro i hi
    rw [signed_eq]
    exact Nat.succ_le_succ ((a.widths.magnitudes _ hi).trans (Nat.add_le_add_left bound _))

#print axioms factor
#print axioms atWidth
#print axioms timeFactor
#print axioms cursorWidth
#print axioms scheduled_polynomial
#print axioms scheduled_public
#print axioms growth_bits
#print axioms Priced.polynomial
end CVPRelease.RisePrice
