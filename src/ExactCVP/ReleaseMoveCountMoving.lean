import ExactCVP.ReleaseMoveCountCost

/-! # Interpretation of the three registers by the downstream movement driver -/

namespace CVPRelease.MoveCount

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open CVP.Parameters (Schedule hot)
open Grid (entryBits)
open GridRAM (fields)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {m n p u H k : ℕ} {s : Memory} {A : Basis m n} {c : Schedule}

theorem MoveOne.values (out : MoveOne u H k s) :
    (s 230).toNat = u ∧ (s 231).toNat = H ∧ (s 232).toNat = k := by
  simp only [out.exponent, out.height, out.remaining, Int.toNat_natCast, and_self]

theorem Result.tape (out : Result A c p s) :
    s 236 = (NetTape.binBits (s 231).toNat : ℤ) ∧
    s 233 = (Range.binCount (s 231).toNat : ℤ) ∧
    s 234 = ((2^(132*hot c n+1) : ℕ) : ℤ) ∧
    NetTape.length n (s 231).toNat =
      2*(s 236).toNat + ((s 231).toNat+16) + n*((s 231).toNat+17) + ((s 231).toNat+1) := by
  have h := out.arithmetic.counts
  rw [out.moveOne.values.2.1, h.digits, h.bin, h.multiplier, Int.toNat_natCast,
    NetTape.length_eq, bins, Moves.bits_eq_clog]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem Result.prefix (out : Result A c p s) :
    ForestInput.prefixOf A (hot c n) 4 = List.take (α := Spec.Coeff n) (s 232).toNat := by
  rw [out.moveOne.values.2.2]
  rfl

theorem Result.count_width (out : Result A c p s) :
    bits (s 232) ≤ 4*hBound m n (Spec.svpBits A).length + 132*n + 51 := by
  have a := h_le A le_rfl
  have b := hot_le c n
  rw [out.moveOne.remaining, Setup.bits_nat]
  apply (count_size (Moves.height A (Moves.gridExponent A)) (hot c n)).trans
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 4 a)
    (Nat.mul_le_mul_left 132 b)) _

variable {M : Type → Type} [Monad M]

/-- The downstream ordered repetition semantics, separate from the physical
setup. Each iteration obtains a fresh tape before invoking the plan. -/
def ordered {α : Type} (action : M α) : ℕ → M (List α)
  | 0 => pure []
  | i+1 => action >>= fun x => List.cons x <$> ordered action i

/-- The consumer takes its radius, tape height and number of draws
independently. No recomputation of the count occurs here. -/
def driver (A : Basis m n) (supply : RecPlan.SupplyBits M)
    (service : Spec.Basis m n → M (Spec.Coeff n)) (u H k : ℕ) : M (List (Spec.Coeff n)) :=
  let draw := supply (NetTape.length n H) >>= fun tape =>
    NetTape.program A H tape pure Functor.map service
  Moves.keep A u <$> ordered draw k

/-- The result specializes the actual monadic program, including the
ordered repetition, the tape request and the final clipping operation. -/
theorem Result.moving (out : Result A c p s) (supply : RecPlan.SupplyBits M)
    (service : Spec.Basis m n → M (Spec.Coeff n)) :
    ForestInput.moving A supply service c 4 =
      driver A supply service (s 230).toNat (s 231).toNat (s 232).toNat := by
  obtain ⟨eu, eH, ek⟩ := out.moveOne.values
  rw [eu, eH, ek]
  dsimp only [ForestInput.moving, RobustNet.program, driver]
  apply congrArg (Functor.map (Moves.keep A (Moves.gridExponent A)))
  generalize Moves.repetitions _ _ _ = r
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [ordered, ← ih]
    rfl

/-- Distributional specialization with arbitrary service errors. -/
theorem Result.moving_law (out : Result A c p s) (K : NetTape.Service m n) :
    ForestInput.moving A RecPlan.fair K c 4 =
      (GDD.Prob.iidList
        ((Draw.fairBits (NetTape.length n (s 231).toNat)).bind fun tape =>
          NetTape.program A (s 231).toNat tape PMF.pure PMF.map K)
        (s 232).toNat).map (Moves.keep A (s 230).toNat) := by
  obtain ⟨eu, eH, ek⟩ := out.moveOne.values
  rw [eu, eH, ek, ForestInput.moving_law, RobustNet.sample_eq]

#print axioms ordered
#print axioms driver
#print axioms Result.tape
#print axioms Result.prefix
#print axioms Result.count_width
#print axioms Result.moving
#print axioms Result.moving_law

end CVPRelease.MoveCount
