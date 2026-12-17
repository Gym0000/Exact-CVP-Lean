import ExactCVP.ReleaseTabSelectOrigin

/-! Price in terms of the original address and input lengths. The only
numerical row count factor is the outer u+1. -/

namespace CVPRelease.TabSelect

open LinftySVP.Algorithm (Memory Program State run addressBits bits bits_mul_bound)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable TableAt RowAt)
open TableRows (distinct select score margin)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

def addrBound (base pc p n u : ℕ) :=
  digits base + digits pc + 2*digits p + 4*digits n + 4*digits u + 10

def wordLimit (base pc p n u w : ℕ) :=
  wordBound n w (digits p) (digits n) (digits u) (addrBound base pc p n u)

def timeBound (base pc p n u w : ℕ) :=
  bitCost p n u w (addrBound base pc p n u) (rate p n w (digits u))

theorem time_formula (base pc p n u w : ℕ) :
    timeBound base pc p n u w =
      (u+1) * ((1 + 3*addrBound base pc p n u + (wordLimit base pc p n u w + 1)^2) *
        rate p n w (digits u)) := by
  unfold timeBound bitCost tickPrice wordLimit
  rw [Nat.mul_left_comm]
  rfl

theorem top_bits (base p n u : ℕ) :
    (top base p n u).size ≤ base.size + 2*p.size + 4*n.size + 4*u.size + 8 := by
  have := TrimRAM.size_prod u n
  have := TrimRAM.size_prod p n
  have := TrimRAM.size_prod 3 u
  have : Nat.size 3 = 2 := by decide
  have := TrimRAM.size_sum base (u*n)
  have := TrimRAM.size_sum (base + u*n) (3*u)
  have := TrimRAM.size_sum (base + u*n + 3*u) (u*n)
  have := TrimRAM.size_sum (base + u*n + 3*u + u*n) (u*n)
  have := TrimRAM.size_sum (base + u*n + 3*u + u*n + u*n) (p*n)
  have := TrimRAM.size_sum (base + u*n + 3*u + u*n + u*n + p*n) p
  unfold top
  omega

theorem address_bound (base pc p n u : ℕ) :
    addressBits (max (top base p n u) (pc+441)) ≤ addrBound base pc p n u := by
  have := top_bits base p n u
  have := TrimRAM.size_sum pc 441
  have : Nat.size 441 = 9 := by decide
  change Nat.size (max _ _) ≤ _
  simp only [addrBound, digits_eq]
  rcases le_total (top base p n u) (pc+441) with h | h
  · rw [max_eq_right h]
    omega
  · rw [max_eq_left h]
    omega

theorem cost_mono {a b : ℕ} (le : a ≤ b) (p n u w f : ℕ) :
    bitCost p n u w a f ≤ bitCost p n u w b f := by
  apply Nat.mul_le_mul_right
  unfold tickPrice wordBound
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 le) _)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left le _) _) _) _)

theorem Charged.limits {base p n u w j cap : ℕ} {P : Program} {a z : State} {E : Finset ℕ}
    (h : Charged (top base p n u) (a.pc+441) p n u w (rate p n w u.size)
      selector P a z j cap E) :
    PrefixBounds P a j (top base p n u) (wordLimit base a.pc p n u w) ∧
      z.time ≤ a.time + timeBound base a.pc p n u w := by
  have le := address_bound base a.pc p n u
  constructor
  · apply h.words.mono le_rfl
    simp only [wordLimit, digits_eq, wordBound]
    omega
  · rw [timeBound, digits_eq]
    exact h.cost.trans (Nat.add_le_add_left (cost_mono le ..) _)

variable {p n base : ℕ} {c : Scalars} {X : IntTable p n} {y : Fin p → ℤ}
    {A : Basis p n} {t : Fin p → ℚ} {qSq : ℚ} {s : Memory} {xs : List (Coeff n)}

/-- Proof budget for the compact layout, determined by input data alone. -/
def sizedWindow (base : ℕ) (c : Scalars) (X : IntTable p n) (y : Fin p → ℤ)
    (xs : List (Coeff n)) :=
  window (top base p n xs.length) p n xs.length (dataWidth c X y xs)

theorem adjacent_run (hi : 258 ≤ base)
    (h : Input (adjacent base p n xs.length) c X y xs s) (rep : Represents c X y A t qSq) :
    Runs (sizedWindow base c X y xs) selector s
      (ticks p n xs.length (DedupPayload.dataWidth xs.get) (distinct xs).length)
      (footprint (adjacent base p n xs.length) xs.length n (distinct xs).length
        (answer c A t qSq xs).length) (Result (adjacent base p n xs.length) c X y A t qSq xs) :=
  selector_run (adjacent_layout hi le_rfl) h (bounds_data ..) le_rfl rep

#print axioms sizedWindow
#print axioms adjacent_run
#print axioms addrBound
#print axioms wordLimit
#print axioms timeBound
#print axioms time_formula
#print axioms Charged.limits

end CVPRelease.TabSelect
