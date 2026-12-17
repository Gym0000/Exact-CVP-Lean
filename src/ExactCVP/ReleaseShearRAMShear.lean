import ExactCVP.ReleaseShearRAMReaderBoundary

/-!
# Bounding the concrete shear from the level index

All off-diagonal entries of the binary lift are bits. The cyclic visit
bound suffices for every diagonal entry, independent of the key.
-/

namespace CVPRelease.ShearRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open CVP.BinaryFiber CVP.CircleKeys

variable {d r k m w : ℕ}

def shearBits (J : ℕ) := (J+2)/3 + 1

theorem shear_word (M : Maps (15*d) r) (J : ℕ) (l j : Fin (15*d+r)) :
    bits (Shear.T M J l j) ≤ shearBits J := by
  have zero : bits 0 ≤ shearBits J := Nat.zero_le _
  have one : bits 1 ≤ shearBits J := Nat.succ_le_succ (Nat.zero_le _)
  cases l using Fin.addCases <;> cases j using Fin.addCases
  · rename_i l j
    rw [Shear.T_left_left]
    split
    · change ((2:ℤ)^visits d J l).natAbs.size ≤ _
      rw [Int.natAbs_pow]
      exact (Nat.size_pow (n := visits d J l)).le.trans (Nat.succ_le_succ (visits_le d J l))
    · exact zero
  · rename_i l j
    rcases Shear.T_binary M J l j with e | e
    · rw [e]; exact zero
    · rw [e]; exact one
  · rw [Shear.T_right_left]; exact zero
  · rw [Shear.T_right_right]
    split
    · exact one
    · exact zero

/-- A common input budget for the selected cache words and the concrete
shear. This number appears only in the proof and the resource formulas. -/
def levelBits (w J : ℕ) := max w (shearBits J)

theorem level_sizes (C : LevelReuse.Cache (15*d+r)) (M : Maps (15*d) r) (J : ℕ)
    (i : Fin (15*d+r)) (line : ∀ j, bits (C.entries i j) ≤ w) (target : bits (C.target i) ≤ w) :
    Sizes (fromCache C (Shear.T M J) i) (levelBits w J) :=
  ⟨fun j => (line j).trans (le_max_left ..),target.trans (le_max_left ..),
    fun l j => (shear_word M J l j).trans (le_max_right ..)⟩

/-- A nonempty doubled block and a binary cross-block column. At J = 1
the divisor is 6. The dot for column 1 is -2 and the cross-block dot
is 3 - 1 + 2 = 4. The output includes the last denominator. -/
theorem binary_cross_block {p : Pointers} {u : Memory} (sep : Separated p (15*1+1) 1) :
    let M : Maps (15*1) 1 := fun _ _ => (⟨1,by decide⟩ : Fin 2)
    let C : LevelReuse.Cache (15*1+1) :=
      ⟨1,fun _ => 1,fun _ j => if j.val = 0 then 3 else if j.val = 1 then -1
        else if j.val = 15 then 2 else 0,fun _ => -9⟩
    Input p (fromCache C (Shear.T M 1) 0) u →
      Runs (window p 16 4 1) text u (ticks 16 4) (writes p.dst 16) (fun v =>
        WordsAt v p.dst (LevelReuse.words C M 1 0) ∧
        v p.dst = -3 ∧ v (p.dst+1) = 2 ∧
        v (p.dst+2) = 0 ∧ v (p.dst+3) = 1 ∧
        v (p.dst+4) = -1 ∧ v (p.dst+5) = 3 ∧
        v (p.dst+32) = 2 ∧ v (p.dst+33) = 3) := by
  intro M C input
  let x := fromCache C (Shear.T M 1) 0
  have line (j : Fin (15*1+1)) : bits (C.entries 0 j) ≤ 4 := by
    dsimp only [C]
    split_ifs <;> decide
  have sz : Sizes x 4 := level_sizes C M 1 0 line (by decide)
  have pos : 0 < x.divisor := by decide
  have b : Bounds (window p 16 4 1) p x 4 := ⟨sep.single 4,sz.fits pos,le_rfl⟩
  apply (runs b input).result
  intro v _ out
  have o : x.offset = ⟨-3,2,by decide,by decide⟩ := by decide
  have z : x.coeff 0 = ⟨0,1,by decide,by decide⟩ := by decide
  have a : x.coeff 1 = ⟨-1,3,by decide,by decide⟩ := by decide
  have e : x.coeff 15 = ⟨2,3,by decide,by decide⟩ := by decide
  obtain ⟨num,den,row⟩ := CenterRAM.row_fields.mp out
  have h0 := row 0
  have h1 := row 1
  have h15 := row 15
  rw [o] at num den
  rw [z] at h0
  rw [a] at h1
  rw [e] at h15
  rw [← cache_words]
  exact ⟨out,num,den,h0.1,h0.2,h1.1,h1.2,h15.1,h15.2⟩

#print axioms shearBits
#print axioms levelBits
#print axioms shear_word
#print axioms binary_cross_block
end CVPRelease.ShearRAM
