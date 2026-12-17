import ExactCVP.ReleaseCorrFuelBasis

/-! # A precise register frame for the library normalization call -/

namespace CVPRelease.CorrFuel

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add Instr)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)
open GridRAM (image moveJump)

variable {W : Window} {s u : Memory} {k b x y : ℕ} {q : ℚ}

/-- A small local bank together with the structured compiler's control cell. -/
def bankWrites : Finset ℕ := Finset.Icc 20 40 ∪ {256}

theorem mem_bank {a : ℕ} : a ∈ bankWrites ↔ (20 ≤ a ∧ a ≤ 40) ∨ a = 256 := by
  simp [bankWrites, or_comm]

/-- Stores and random draws are excluded. Jumps never write memory. -/
def localOp : Instr → Bool
  | .const d _ | .add d _ _ | .sub d _ _ | .mul d _ _ | .ediv d _ _
  | .emod d _ _ | .load d _ => decide ((20 ≤ d ∧ d ≤ 40) ∨ d = 256)
  | .jmpPos _ _ => true
  | _ => false

theorem norm_local : (image Scalar.normCore 0).all localOp = true := rfl

theorem norm_shift (pc : ℕ) :
    image Scalar.normCore pc = (image Scalar.normCore 0).map (moveJump pc) := rfl

theorem local_write {i : Instr} {pc a : ℕ} (ok : localOp i = true)
    (hit : writeTarget s (moveJump pc i) = some a) : a ∈ bankWrites := by
  rw [mem_bank]
  cases i <;> simp_all [moveJump, localOp, writeTarget]

/-- The library's general temporary bank extends past 120. Confinement to
the relocated instruction image proves the smaller prefix footprint. -/
theorem norm_prefix (path : Steps W Scalar.normCore s u k) :
    PrefixIn Scalar.normCore s k bankWrites := by
  intro P z hz live here j hj v hv _ i fetch a hit
  obtain ⟨op, mem, eq⟩ := GridRAM.confined path hz live here hj hv
  obtain rfl := Option.some.inj (fetch.symm.trans eq)
  change i ∈ image Scalar.normCore z.pc at mem
  rw [norm_shift] at mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  exact local_write (List.all_eq_true.mp norm_local r hr) hit

/-- Normalize both positive words, with cost bounded before reduction. -/
theorem norm_run (room : 256 < W.hi) (wide : b ≤ (W.env 0).width)
    (num : s 20 = (x : ℤ)) (den : s 21 = (y : ℤ))
    (wx : x.size ≤ b) (wy : y.size ≤ b) (hy : 0 < y)
    (val : (x : ℚ) / y = q) :
    Runs W Scalar.normCore s (22+12*b) bankWrites (fun v =>
      v 20 = (q.num.natAbs : ℤ) ∧ v 21 = (q.den : ℤ) ∧
      q.num.natAbs.size ≤ b ∧ q.den.size ≤ b) := by
  have one : 1 ≤ b := (Nat.size_pos.mpr hy).trans_le wy
  obtain ⟨v,j,path,cost,pair,fit⟩ :=
    WarmTargets.normalize_trace room one wide num den wx wy (by simpa using val)
  have nn : 0 ≤ q := by rw [← val]; positivity
  have eq : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr nn)
  have trace : Scalar.Trace W bankWrites Scalar.normCore s v j :=
    ⟨path.steps, norm_prefix path.steps⟩
  exact ⟨v,j,trace.steps,cost,⟨pair.num.trans eq.symm,pair.den,fit⟩,trace.frame,trace.prefixIn⟩

#print axioms norm_local
#print axioms norm_prefix
#print axioms norm_run

end CVPRelease.CorrFuel
