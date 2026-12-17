import ExactCVP.ReleaseCacheRAMWidth

/-! # An input-length specialization for the cleared rational instance -/

namespace CVPRelease.CacheRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column Table dot basis)
open GramRAM (Packed Small DotInput DotLayout GramLayout dotText dotTicks dotWrites
  dotWidth dot_bits dot_fits dot_exact mem_dotWrites Placed code)
open Edge (ExactRun RowAt Fits)

variable {W : Window} {s u : Memory} {p q a m n w k : ℕ} {D : ℤ}
  {X : Data m n} {y : Column m} {S : Table m n}

open GramScale (columns rhs tab)
open Spec (cvpBits)
variable {B : Spec.Basis m n} {t : Fin m → ℚ} {P : Program} {z : State}

/-- These estimates use the bit string alone. They require no second physical
copy in the row-major format produced by denominator clearing. -/
theorem wire_small (B : Spec.Basis m n) (t : Fin m → ℚ) :
    Small (cvpBits B t).length (columns B t) (rhs B t) := by
  have aux (j : Fin (m*n+m)) := (DenomRAM.scaled_bits (DenomRAM.pairs B t) j).trans
    (DenomRAM.public_payload B t)
  constructor
  · intro j i
    have h := aux (Fin.castAdd m (DenomRAM.offset i j))
    rw [DenomRAM.public_scaled,DenomRAM.matrix_index] at h
    exact h
  · intro i
    have h := aux (Fin.natAdd (m*n) i)
    rw [DenomRAM.public_scaled,DenomRAM.target_index] at h
    exact h

theorem wire_den (B : Spec.Basis m n) (t : Fin m → ℚ) :
    (0 : ℤ) < Twice.inputDen B t ∧ bits (Twice.inputDen B t : ℤ) ≤ (cvpBits B t).length := by
  rw [Twice.inputDen_eq]
  exact ⟨Int.natCast_pos.mpr (CVPBase.Distance.denominator_pos B t),Twice.denominator_bits B t⟩

/-- Every field of the rational instance is read from the materialized cache.
The basis and target are used here to identify the resulting rational numbers. -/
theorem rational_readout (h : Materialized a (LevelReuse.prepare B t) u)
    (full : LinearIndependent ℚ B.col) (i : Fin n) :
    let d := u (predecessors a n+i.val)
    let e := u (diagonals a n+i.val)
    let den := u (denominator a n)
    0 < den ∧ 0 < d ∧ 0 < e ∧
    (e : ℚ) / (d * (den : ℚ)^2) = CVPBase.gsLengthSq B i ∧
    (u (targets a n+i.val) : ℚ) / e = CVPBase.gsCoordinate B i t ∧
    ∀ j : Fin n, (u (a+i.val*n+j.val) : ℚ) / e = CVPBase.gsCoeff B i j := by
  simp only [h.prev,h.diag,h.den,h.target,h.entries]
  exact LevelReuse.raw t full i

/-- One cleared input, no supplied bounds, no preexisting Gram table. -/
theorem prepare_release (lay : Buffers p q a m n)
    (sep : Disjoint (rg q ((n+1)*m)) (rg p ((n+1)*m)))
    (h : Initial p q a (Twice.inputDen B t) (columns B t) (rhs B t) z.mem)
    (full : LinearIndependent ℚ B.col) (live : z.halted = false)
    (here : At P z.pc (fullProgram z.pc)) :
    let w := (cvpBits B t).length
    let A := addressBudget p q a m n z.pc
    ∃ v, Charged (window p q a m n w) P z v fullText 163 (fullTicks m n)
        (fullWrites p a m n) (Complete p q a (Twice.inputDen B t) (columns B t) (rhs B t)) ∧
      LinftySVP.Algorithm.LinkedBounds.PrefixBounds P z (fullTicks m n)
        (limit p q a m n) (operandBudget m n w A) ∧
      v.time ≤ z.time + priceBudget m n w A * fullTicks m n ∧
      Materialized a (LevelReuse.prepare B t) v.mem ∧
      WordsAt v.mem a (words (LevelReuse.prepare B t)) := by
  obtain ⟨pos,den⟩ := wire_den B t
  obtain ⟨v,done,bounds,time,flat⟩ := release lay sep h (GramScale.independent B t full)
    (wire_small B t) pos den live here
  exact ⟨v,done,bounds,time,done.result.cache,flat⟩

#print axioms wire_small
#print axioms wire_den
#print axioms rational_readout
#print axioms prepare_release
end CVPRelease.CacheRAM
