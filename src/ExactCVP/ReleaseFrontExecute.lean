import ExactCVP.ReleaseFrontEncoding
import ExactCVP.ReleaseFrontCorrection

/-!
# From a uniform string to the ordered list of roots

The executable functions use integer coordinates. The PMF and the
lattice equivalences occur only in the correctness statements.
-/

namespace CVPRelease.Front

open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.ParityMass
open CVP.GaussianMass GDD.Prob

variable {d m n k B a₀ w R : ℕ}

/-- Run the original front end on its complete random input. -/
def execute (split : Split d m n) (order : Order d m n) (k a₀ w R : ℕ)
    (sample : Sampler d m n B) (x : Bits (totalBits d m n k w B R)) : List (Vec n) :=
  runForest split order a₀ w (readHistory k w R sample x)

/-- A worst-case list bound for every bit string. No accuracy, width, or
probabilistic premise is used, even if every shear is exceptional. -/
theorem execute_length (split : Split d m n) (order : Order d m n) (k a₀ w R : ℕ)
    (sample : Sampler d m n B) (x : Bits (totalBits d m n k w B R)) :
    (execute split order k a₀ w R sample x).length ≤ R * 2^(a₀+19*d+4*w) := by
  have h := runForest_length split order a₀ w (readHistory k w R sample x)
  rw [history_length] at h
  exact h

theorem execute_card (split : Split d m n) (order : Order d m n) (k a₀ w R : ℕ)
    (sample : Sampler d m n B) (x : Bits (totalBits d m n k w B R)) :
    (execute split order k a₀ w R sample x).toFinset.card ≤ R * 2^(a₀+19*d+4*w) :=
  (List.toFinset_card_le _).trans (execute_length split order k a₀ w R sample x)

section Law

variable {G : Type*} [AddCommGroup G] (e : G ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ))
    (b : G ≃+ Vec n) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)

/-- Equality of ordered list laws, before any pass of correction or filtering. -/
theorem execute_law (k a₀ w R : ℕ) (sample : Sampler d m n B) :
    (Poisson.uniform (Bits (totalBits d m n k w B R))).map
      (execute (fun z => e (b.symm z)) order k a₀ w R sample) =
      (iidList (trial (groups k) k w sample) R).map (roots e b order a₀ w) := by
  rw [← map_readHistory, PMF.map_comp]
  rfl

/-- Transfer any downstream observation of the complete list to uniform bits. -/
theorem execute_event (k a₀ w R : ℕ) (sample : Sampler d m n B) (D : Set (List (Vec n))) :
    eventProb (Poisson.uniform (Bits (totalBits d m n k w B R)))
      {x | execute (fun z => e (b.symm z)) order k a₀ w R sample x ∈ D} =
      eventProb (iidList (trial (groups k) k w sample) R)
        {h | roots e b order a₀ w h ∈ D} := by
  have eq := congrArg (fun μ => eventProb μ D) (execute_law e b order k a₀ w R sample)
  rw [eventProb_map, eventProb_map] at eq
  exact eq

end Law

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L : AddSubgroup E} [DiscreteTopology L]
    (e : L ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (b : L ≃+ Vec n)
    (order : Fin n ≃ Fin (15*d) ⊕ Fin m) (t : E) (sample : Sampler d m n B) {s : ℝ}

/-- A uniform seed for one complete execution, including its matrix. -/
theorem single_bits (v : L)
    (hk : 3 ≤ k) (hw : (2*(k+1)+1)*(k+1)+4 ≤ w) (hd : 8*(k+1+1) ≤ d)
    (hs : 0 < s) (lower : 16*(d:ℝ) ≤ logRatio L s) (upper : logRatio L s ≤ 17*(d:ℝ))
    (budget : ratio L (-t) s ≤ (2:ℝ)^a₀)
    (near : Neighborhood.excess (offset L (-t)) s (-t + v) ≤ d)
    (prec : Precise e b t sample hs k w) :
    1/32 ≤ eventProb (Poisson.uniform (Bits (treeBits d m n k w B)))
      {x | Hit b v s d (one e b order a₀ w (readTrial k w sample x))} := by
  have h := single e b order t sample v hk (groups_eq k) hw hd hs lower upper budget near prec
  rw [← map_readTrial, eventProb_map] at h
  exact h

/-- The finite uniform experiment, with the witness spelled out in the
coordinates in which the actual list is returned. -/
theorem original (A : Finset L) (R : ℕ)
    (hk : 3 ≤ k) (hw : (2*(k+1)+1)*(k+1)+4 ≤ w) (hd : 8*(k+1+1) ≤ d)
    (hs : 0 < s) (lower : 16*(d:ℝ) ≤ logRatio L s) (upper : logRatio L s ≤ 17*(d:ℝ))
    (budget : ratio L (-t) s ≤ (2:ℝ)^a₀)
    (near : ∀ v ∈ A, Neighborhood.excess (offset L (-t)) s (-t + v) ≤ d)
    (prec : Precise e b t sample hs k w) :
    1 - A.card * (31/32 : ℝ)^R ≤
      eventProb (Poisson.uniform (Bits (totalBits d m n k w B R)))
        {x | ∀ v ∈ A, ∃ z ∈ execute (fun y => e (b.symm y)) order k a₀ w R sample x,
          ∃ a : L, z = b v + (2:ℕ) • b a ∧ NetMass.Q s (a:E) ≤ 19*d/3} := by
  refine le_trans ?_ (execute_event e b order k a₀ w R sample {xs | Covers b A s d xs}).symm.le
  rw [← sub_le_sub_iff_left (a := (1:ℝ)), sub_sub_cancel, ← eventProb_compl]
  exact many e b order t sample A R hk (groups_eq k) hw hd hs lower upper budget near prec

end Geometry
end CVPRelease.Front
