import ExactCVP.ReleaseCanonRowsInput

/-! # Computing the two sets of copy arguments -/

namespace CVPRelease.CanonRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)
open Edge (ExactRun)
open scoped RSA.Machine.Primitives

variable {a : Bases} {c : Schedule} {L m n w g f p d k : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {A B : Basis m n} {t : Fin m → ℚ}
    {s u v z : Memory} {W : Window}

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.Structured.Named.Op (lower)

def initRegs : Finset ℕ := {200,201,202,203,205,206}
def vectorRegs : Finset ℕ := {200,201,202}

theorem init_exact (h : Entry p d f w A t s) :
    ∃ u, ExactRun (window f m n w) (block initOps) s u 7 initRegs ∧
      u 205 = ((m*n : ℕ) : ℤ) ∧ u 206 = 2 ∧ u 203 = (QueryRAM.count m n : ℤ) ∧
      u 200 = ((Spec.basisFields A).length : ℤ) ∧ u 201 = (p : ℤ) ∧ u 202 = (f : ℤ) := by
  let W := window f m n w
  have cap := room f m n w
  change _ = W.hi at cap
  have hi := h.highFree
  have hp := h.endBasis
  have wm : addressBits m ≤ (W.env 0).width := address_word (i := m) (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word (i := n) (by omega)
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wf : addressBits f ≤ (W.env 0).width := address_word (i := f) (by omega)
  have w2 : bits (2 : ℤ) ≤ (W.env 0).width := address_word (i := 2) (by omega)
  have prod : bits ((m : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have twice : bits ((m : ℤ)*n + m*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add]
    exact address_word (by omega)
  have size : bits ((m : ℤ)*n + m*n + 2) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_ofNat (n := 2), ← Nat.cast_add]
    exact address_word (i := m*n + m*n + 2) (by omega)
  have safe : safeBlock W initOps s := by
    simp [initOps, safeBlock, safeOp, lower, instruction, operands, memoryAddresses, eval,
      Finsupp.update_apply, h.rows, h.cols, h.zero, h.basis, h.frontier, prod, twice, size,
      wm, wn, wp, wf, w2]
    omega
  have wr : writesIn initRegs initOps s := by
    simp [initOps, writesIn, lower, writeAddress, initRegs]
  refine ⟨_, ExactRun.ofBlock initOps safe wr, ?_⟩
  simp [initOps, evalBlock, lower, eval, Finsupp.update_apply, h.rows, h.cols, h.zero,
    h.basis, h.frontier, Wire.basisFields_length, QueryRAM.count]
  omega

theorem vector_exact (high : 257 < f) (endp : d+Input.fieldCount m n ≤ f)
    (rows : s 230 = (m : ℤ)) (old : s 250 = (d : ℤ)) (base : s 239 = (f : ℤ))
    (len : s 203 = (QueryRAM.count m n : ℤ)) :
    ∃ u, ExactRun (window f m n w) (block vectorOps) s u 3 vectorRegs ∧
      u 200 = ((2*m : ℕ) : ℤ) ∧ u 201 = ((d+QueryRAM.count m n : ℕ) : ℤ) ∧
      u 202 = ((f+QueryRAM.count m n : ℕ) : ℤ) := by
  let W := window f m n w
  have cap := room f m n w
  change _ = W.hi at cap
  have eq : Input.fieldCount m n = QueryRAM.count m n + 2*m := rfl
  rw [eq] at endp
  have wm : addressBits m ≤ (W.env 0).width := address_word (i := m) (by omega)
  have wd : addressBits d ≤ (W.env 0).width := address_word (i := d) (by omega)
  have wf : addressBits f ≤ (W.env 0).width := address_word (i := f) (by omega)
  have wl : addressBits (QueryRAM.count m n) ≤ (W.env 0).width :=
    address_word (i := QueryRAM.count m n) (by omega)
  have safe : safeBlock W vectorOps s := by
    simp [vectorOps, safeBlock, safeOp, lower, instruction, operands, memoryAddresses,
      eval, Finsupp.update_apply, rows, old, base, len, wm, wd, wf, wl]
    omega
  have wr : writesIn vectorRegs vectorOps s := by
    simp [vectorOps, writesIn, lower, writeAddress, vectorRegs]
  refine ⟨_, ExactRun.ofBlock vectorOps safe wr, ?_⟩
  simp [vectorOps, evalBlock, lower, eval, Finsupp.update_apply, rows, old, base, len, two_mul]

#print axioms init_exact
#print axioms vector_exact

end CVPRelease.CanonRows
