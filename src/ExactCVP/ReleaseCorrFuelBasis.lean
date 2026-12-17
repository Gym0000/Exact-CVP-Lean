import ExactCVP.ReleaseCleanList
import ExactCVP.ReleaseDenomRAM
import ExactCVP.ReleaseGridRAM
import ExactCVP.ReleaseSetupCounters
import ExactCVP.ReleaseWarmTargets

/-! # The product of the canonical basis fields, without any target words -/

namespace CVPRelease.CorrFuel

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add Instr)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {m n p : ℕ} {A : Basis m n} {s : Memory}

def entries (A : Basis m n) (k : Fin (m*n)) := A k.divNat k.modNat

def pairs (A : Basis m n) (k : Fin (m*n)) := DenomRAM.ofRat (entries A k)

/-- The two header cells precede exactly this row-major enumeration. -/
theorem enumerate (A : Basis m n) : List.ofFn (entries A) = Spec.rows A := by
  have h := DenomRAM.flat_order A 0
  rw [DenomRAM.flatRats, List.ofFn_fin_append] at h
  exact List.append_cancel_right h

theorem product_common (A : Basis m n) :
    DenomRAM.product (pairs A) = SquareQuery.common A := by
  change (List.ofFn fun k => (entries A k).den).foldr (· * ·) 1 = _
  rw [← List.prod_eq_foldr, List.ofFn_comp' (entries A) Rat.den, enumerate,
    DenomRAM.matrix_map, List.prod_flatten, List.map_ofFn, List.prod_ofFn]
  simp only [Function.comp_def, List.prod_ofFn, SquareQuery.common, SquareQuery.product_eq]

theorem fits (A : Basis m n) : DenomRAM.Fits (Grid.entryBits A) (pairs A) :=
  fun k => Grid.entry_bounds A k.divNat k.modNat

theorem common_size (A : Basis m n) :
    (SquareQuery.common A).size ≤ 1 + m*n*Grid.entryBits A := by
  rw [← product_common]
  exact (DenomRAM.product_bits _).trans ((DenomRAM.payload_le (fits A)).trans
    (by unfold DenomRAM.workBits; omega))

theorem ready {dst : ℕ} (args : DenomRAM.Args (p+2) dst (m*n) s)
    (data : WordsAt s p (Spec.basisFields A)) :
    DenomRAM.Ready (p+2) dst (pairs A) s := by
  have h := (GridRAM.basis_words.mp data).2.2
  rw [GridRAM.fields, ← enumerate] at h
  exact ⟨args, fun i => (Input.vector_pair _ h i).1, fun i => (Input.vector_pair _ h i).2⟩

theorem cap_eq (A : Basis m n) (d : ℕ) (q : ℚ) :
    CleanList.cap A d q = 2 * (SquareQuery.common A).size + d.size + q.num.natAbs.size + 4 := by
  simp only [CleanList.cap, ScalarBounds.bits_eq_size]
  omega

#print axioms product_common
#print axioms common_size
#print axioms ready
#print axioms cap_eq

end CVPRelease.CorrFuel
