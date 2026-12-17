import ExactCVP.ReleaseGridRAMBoundary
import ExactCVP.ReleaseGridRAMResidentPlaced

/-! # Checks on the single-pointer program and the released definitions -/

namespace CVPRelease.GridRAM

open LinftySVP.Algorithm (Memory Program State run space)
open LinftySVP.Algorithm.Structured (At)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)

namespace Boundary

/-- Only 209 and the original signed basis fields are populated. In
particular none of the four descriptors of the kernel is supplied. -/
noncomputable def residentFixture (s : Memory) : Memory :=
  let v := ((s.update 209 258).update 258 2).update 259 1
  (((v.update 260 (-3)).update 261 4).update 262 0).update 263 1

theorem resident_input (s : Memory) :
    residentFixture s 209 = 258 ∧ WordsAt (residentFixture s) 258 (Spec.basisFields sample) := by
  rw [basis_words, sample_values.1]
  simp [residentFixture, wordsAt_cons, Finsupp.update_apply]

theorem padded (pc : ℕ) (code rest : Program) :
    At (List.replicate pc .halt ++ (code ++ rest)) pc code := by
  have h := (At.self (List.replicate pc .halt ++ (code ++ rest))).right.left
  simpa only [List.length_replicate, Nat.zero_add] using h

/-- The control addresses take eleven bits. Data addresses take nine.
The cost and the bound for every write distinguish those lengths. -/
theorem high_pc (s : Memory) (time peak : ℕ) (rest : Program) :
    let P := List.replicate 1024 (.halt : LinftySVP.Algorithm.Instr) ++ (residentCode 1024 ++ rest)
    let x : State := ⟨1024, residentFixture s, false, time, peak⟩
    ∃ k z, k ≤ 731 ∧ run P k x = PMF.pure z ∧ z.pc = 1128 ∧ z.halted = false ∧
      Args 2 1 260 264 z.mem ∧ z.mem 34 = 346 ∧
      PairAt z.mem 264 (1,16777216) ∧ PairAt z.mem 344 (9^40,2^104) ∧
      WordsAt z.mem 258 [2,1,-3,4,0,1] ∧ WriteBound P x k 765 ∧
      z.time ≤ time + 108377329 ∧ z.peak ≤ max peak (space (residentFixture s) + 82150) ∧
      ∀ fuel, run P (k+fuel) x = run P fuel z := by
  intro P x
  have here : At P 1024 (residentCode 1024) := padded 1024 _ rest
  obtain ⟨base, data⟩ := resident_input s
  obtain ⟨log,z,bound,law,pc,live,out,kept,_,_,_,_,_,_,_,small,cost,pk,_,resume⟩ :=
    resident_placed (x := x) (by decide : 257 < 258) base data rfl here
  have sz := sample_values.2.1
  have ptr := out.cursor
  have head := out.endpoints.1
  have tail : PairAt z.mem 344 (term 2 1 (Grid.entryBits sample) 40) :=
    out.pair (i := 40) (by rw [sz]; decide)
  rw [output_length] at ptr
  rw [sz] at bound ptr head tail small cost pk
  rw [show term 2 1 3 40 = (9^40,2^104) by decide +kernel] at tail
  rw [show Spec.basisFields sample = [2,1,-3,4,0,1] by decide +kernel] at kept
  refine ⟨log.length,z,bound,law,pc,live,out.args,ptr,head,tail,kept,?_,?_,?_,resume⟩
  · change WriteBound P x log.length (tempBits 346 371) at small
    rwa [show tempBits 346 371 = 765 by decide +kernel] at small
  · change z.time ≤ time + charge 346 1128 371 731 at cost
    rwa [show charge 346 1128 371 731 = 108377329 by decide +kernel] at cost
  · change z.peak ≤ max peak (space (residentFixture s) + residentSpace 346 371 41) at pk
    rwa [show residentSpace 346 371 41 = 82150 by decide +kernel] at pk

/-- The empty matrix still has a seed and performs two stores. -/
theorem empty_resident (A : Basis 0 0) {s : Memory} (base : s 209 = 258)
    (rows : s 258 = 0) (cols : s 259 = 0) :
    Runs (residentWindow 0 0 0 258) residentText s 65 (residentWrites 0 0 0 258)
      (fun u => PairAt u 260 (1,4) ∧ u 25 = 0 ∧ u 29 = 1 ∧ u 34 = 262 ∧ u 262 = s 262) := by
  obtain ⟨nil,sz,_⟩ := empty_fields (A := A) (p := 260) rfl
  have data : WordsAt s 258 (Spec.basisFields A) := by
    rw [basis_words, nil]
    exact ⟨rows,cols,wordsAt_nil _ _⟩
  have path := resident_run (p := 258) (by decide) base data
  rw [sz] at path
  apply path.result
  rintro u fr ⟨out,_,_⟩
  have h := out.endpoints.1
  have w := out.header.size
  have n := out.header.length
  have ptr := out.cursor
  rw [output_length] at ptr
  rw [sz] at h w n ptr
  exact ⟨h,w,n,ptr,fr 262 (by rw [residentWrites, Finset.mem_union, mem_writes]; decide)⟩

end Boundary

#print axioms readAt
#print axioms reads
#print axioms fields
#print axioms pack
#print axioms stores
#print axioms output
#print axioms ratio
#print axioms term
#print axioms prepTicks
#print axioms fillTicks
#print axioms scanText
#print axioms maxText
#print axioms measure
#print axioms fillLog
#print axioms count
#print axioms last
#print axioms exponent
#print axioms fields_bits
#print axioms Boundary.high_pc
#print axioms Boundary.empty_resident

end CVPRelease.GridRAM
