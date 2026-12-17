import ExactCVP.ReleaseCanonRowsAdapters

/-! # Materializing the new rational instance at the measured frontier -/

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

theorem mem_loop {i l : ℕ} : i ∈ loopWrites d l ↔
    (i = 20 ∨ i = 22 ∨ i = 200 ∨ i = 256) ∨ d ≤ i ∧ i < d+l := by
  simp only [loopWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]

theorem mem_copy {i : ℕ} : i ∈ copyWrites f m n ↔
    (i = 20 ∨ i = 22 ∨ 200 ≤ i ∧ i ≤ 203 ∨ i = 205 ∨ i = 206 ∨ i = 256) ∨
    f ≤ i ∧ i < f + Input.fieldCount m n := by
  simp only [copyWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]
  omega

theorem copy_keep (fr : SameOutside (copyWrites f m n) s u)
    (i : ℕ) (h : i < f) (good : i = 21 ∨ 207 ≤ i ∧ i ≠ 256) : u i = s i := by
  apply fr
  rw [mem_copy]
  omega

theorem count_eq (m n : ℕ) : Input.fieldCount m n = QueryRAM.count m n + 2*m := rfl

theorem basis_copy (h : Entry p d f w A t s) :
    ∃ u, ExactRun (window f m n w) basisText s u (7+loopTicks (QueryRAM.count m n))
      (copyWrites f m n) ∧ WordsAt u f (Spec.basisFields A) ∧
      u 205 = ((m*n : ℕ) : ℤ) ∧ u 206 = 2 ∧ u 203 = (QueryRAM.count m n : ℤ) := by
  obtain ⟨b, init, prod, two, len, count, src, dst⟩ := init_exact h
  have hp := h.high
  have top := h.endBasis
  have cap := room f m n w
  have hl : (Spec.basisFields A).length = QueryRAM.count m n := Wire.basisFields_length A
  have data : WordsAt b p (Spec.basisFields A) := by
    intro i
    refine (init.frame _ ?_).trans (h.current i)
    simp only [initRegs, Finset.mem_insert, Finset.mem_singleton]
    omega
  obtain ⟨u, path, out⟩ := copy_loop (W := window f m n w) hp (show p +
      (Spec.basisFields A).length ≤ f by rw [hl]; exact top) (by rw [Wire.basisFields_length]; omega)
    ((init.frame 254 (by decide)).trans h.one) count src dst data (basis_width f h.bound)
  rw [hl] at path
  have si : initRegs ⊆ copyWrites f m n := by
    intro i hi
    simp only [initRegs, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_copy]
    omega
  have sl : loopWrites f (QueryRAM.count m n) ⊆ copyWrites f m n := by
    intro i hi
    rw [mem_loop] at hi
    rw [mem_copy, count_eq]
    omega
  exact ⟨u, (init.enlarge si).seq (path.enlarge sl), out,
    (path.frame _ (by rw [mem_loop]; omega)).trans prod,
    (path.frame _ (by rw [mem_loop]; omega)).trans two,
    (path.frame _ (by rw [mem_loop]; omega)).trans len⟩

structure Copied (f : ℕ) (A : Basis m n) (t : Fin m → ℚ) (u : Memory) : Prop where
  fields : WordsAt u f (Input.fields A t)
  area : u 205 = ((m*n : ℕ) : ℤ)
  two : u 206 = 2
  vectorBase : u 202 = ((f+QueryRAM.count m n : ℕ) : ℤ)

theorem copy_exact (h : Entry p d f w A t s) :
    ∃ u, ExactRun (window f m n w) copyText s u (copyTicks m n) (copyWrites f m n) ∧
      Copied f A t u := by
  obtain ⟨b, first, data, prod, two, len⟩ := basis_copy h
  have hf := h.highFree
  have hd := h.oldHigh
  have cap := room f m n w
  have endp := h.endWire
  have keep := copy_keep first.frame
  obtain ⟨r, init, count, src, dst⟩ := vector_exact (w := w) hf endp
    ((keep 230 (by omega) (by omega)).trans h.rows)
    ((keep 250 (by omega) (by omega)).trans h.original)
    ((keep 239 (by omega) (by omega)).trans h.frontier) len
  rw [count_eq] at endp
  have vi (i : ℕ) (hi : 202 < i) : r i = b i := by
    apply init.frame
    simp only [vectorRegs, Finset.mem_insert, Finset.mem_singleton]
    omega
  have vec : WordsAt r (d+QueryRAM.count m n) (vector t) := by
    intro i
    have lt := i.isLt.trans_eq (vector_length t)
    exact (vi _ (by omega)).trans ((keep _ (by omega) (by omega)).trans (h.rhs i))
  have one := (vi 254 (by decide)).trans ((keep 254 (by omega) (by omega)).trans h.one)
  rw [← vector_length t] at count
  obtain ⟨u, path, out⟩ := copy_loop (W := window f m n w)
    (show 257 < d+QueryRAM.count m n by omega)
    (show d+QueryRAM.count m n + (vector t).length ≤ f+QueryRAM.count m n by
      rw [vector_length]; omega)
    (by rw [vector_length, QueryRAM.count]; omega)
    one count src dst vec (target_width f h.bound)
  rw [vector_length] at path
  have si : vectorRegs ⊆ copyWrites f m n := by
    intro i hi
    simp only [vectorRegs, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_copy]
    omega
  have sl : loopWrites (f+QueryRAM.count m n) (2*m) ⊆ copyWrites f m n := by
    intro i hi
    rw [mem_loop] at hi
    rw [mem_copy, count_eq]
    omega
  refine ⟨u, first.seq ((init.enlarge si).seq (path.enlarge sl)), ?_,
    (path.frame _ (by rw [mem_loop]; omega)).trans ((vi _ (by decide)).trans prod),
    (path.frame _ (by rw [mem_loop]; omega)).trans ((vi _ (by decide)).trans two),
    (path.frame _ (by rw [mem_loop]; omega)).trans dst⟩
  apply OutStream.words_append
  · intro i
    have lt : i.val < QueryRAM.count m n := i.isLt.trans_eq (Wire.basisFields_length A)
    exact (path.frame _ (by rw [mem_loop]; omega)).trans ((vi _ (by omega)).trans (data i))
  · rw [Wire.basisFields_length]
    exact out

#print axioms basis_copy
#print axioms copy_exact

end CVPRelease.CanonRows
