import ExactCVP.ReleaseGridRAMInterface

/-! # Boundary tests on real returning executions -/

namespace CVPRelease.GridRAM.Boundary

open LinftySVP.Algorithm (bits Memory Program State run space)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open Grid (entryBits)

variable {m n p d : ℕ} {A : Basis m n} {s : Memory}

theorem empty_fields (h : m*n = 0) :
    fields A = [] ∧ entryBits A = 0 ∧ reads p (fields A) = [] := by
  have nil : fields A = [] := List.length_eq_zero_iff.mp (by rw [fields_length, h])
  rw [← fields_bits, nil]
  exact ⟨rfl, rfl, rfl⟩

/-- For zero columns, the two bases may coincide. The input descriptor
may point at arbitrary nonzero data. The entire output is one pair. -/
theorem zero_columns (A : Basis m 0) (args : Args m 0 258 258 s) :
    Runs (window m 0 0 258 258) text s (6*(1+m*2)+51) (writes 258 1)
      (fun u => u 25 = 0 ∧ u 29 = 1 ∧ u 31 = 1 ∧ u 32 = 1 ∧
        u 258 = 1 ∧ u 259 = (2:ℤ)^(1+m*2) * (2:ℤ)^(1+m*2) ∧
        u 34 = 260 ∧ ∀ a ≥ 260, u a = s a) := by
  obtain ⟨nil, size, _⟩ := empty_fields (A := A) (p := 258) (Nat.mul_zero m)
  have data : WordsAt s 258 (fields A) := by rw [nil]; exact wordsAt_nil _ _
  have path := runs (by decide : 257 < 258) (by decide : 257 < 258)
    (by simp) args data
  have num : count m 0 0 = 1 := by simp [count, last, Grid.steps]
  have time : ticks m 0 0 = 6*(1+m*2)+51 := by
    simp [ticks_eq, exponent, Grid.denomBits, last, Grid.steps, Nat.mul_comm]
  rw [size, num, time] at path
  apply path.result
  intro u fr h
  have pair := h.endpoints.1
  have len := h.header.length
  have ptr := h.cursor
  have width := h.header.size
  rw [size, num] at len
  rw [output_length, size, num] at ptr
  rw [size] at width
  refine ⟨width, len, h.header.mulNum, h.header.mulDen, pair.1, ?_, ptr, ?_⟩
  · rw [pair.2, size]
    simp [Grid.square, Grid.seed, Nat.pow_eq, Grid.denomBits]
  · exact fun a ha => fr a (by rw [mem_writes]; omega)

/-- No rows gives a zero maximum even with positive rank. All 29 pairs
are generated, through the endpoint at position 28. -/
theorem zero_rows (A : Basis 0 2) (args : Args 0 2 258 258 s) :
    Runs (window 0 2 0 258 258) text s 349 (writes 258 29)
      (fun u => u 25 = 0 ∧ u 29 = 29 ∧ PairAt u 258 (1,64) ∧
        PairAt u 314 (25^28,64*16^28) ∧ u 316 = s 316) := by
  obtain ⟨nil, size, _⟩ := empty_fields (A := A) (p := 258) rfl
  have data : WordsAt s 258 (fields A) := by rw [nil]; exact wordsAt_nil _ _
  have path := runs (by decide : 257 < 258) (by decide : 257 < 258)
    (by simp) args data
  rw [size] at path
  apply path.result
  intro u fr h
  have w := h.header.size
  have l := h.header.length
  rw [size] at w l
  have tail : PairAt u (258+2*28) (term 0 2 (entryBits A) 28) :=
    h.pair (by rw [size]; decide)
  rw [size, show term 0 2 0 28 = (25^28,64*16^28) by decide +kernel] at tail
  have head := h.endpoints.1
  rw [size] at head
  exact ⟨w,l,head,tail,fr 316 (by rw [mem_writes]; decide)⟩

def zeroEntry : Basis 1 1 := Matrix.of fun _ _ => ⟨0,1,by decide,by decide⟩

theorem zero_numerator (args : Args 1 1 258 260 s) (num : s 258 = 0) (den : s 259 = 1) :
    Runs (window 1 1 1 258 260) text s 353 (writes 260 21)
      (fun u => u 25 = 1 ∧ u 26 = 4 ∧ u 28 = 10 ∧ PairAt u 260 (1,1024) ∧
        PairAt u 262 (9,4096) ∧ u 258 = 0 ∧ u 259 = 1) := by
  have data : WordsAt s 258 (fields zeroEntry) := by
    rw [show fields zeroEntry = [0,1] by decide +kernel, wordsAt_cons, wordsAt_cons]
    exact ⟨num,den,wordsAt_nil _ _⟩
  have path := adjacent (by decide : 257 < 258) args data
  rw [show entryBits zeroEntry = 1 by decide +kernel] at path
  apply path.result
  intro u fr h
  exact ⟨h.header.size, h.header.denom, h.header.height, h.endpoints.1,
    h.pair (i := 1) (by decide +kernel), (fr 258 (by rw [mem_writes]; decide)).trans num,
    (fr 259 (by rw [mem_writes]; decide)).trans den⟩

/-- The sign of the maximum field is negative. Output ends at the source
base, testing the reverse adjacency and both columns in the single row. -/
def wideNum : Basis 1 2 := Matrix.of fun _ j =>
  if j.val = 0 then ⟨-8,3,by decide,by decide⟩ else ⟨1,2,by decide,by decide⟩

theorem reverse_adjacent (args : Args 1 2 436 258 s) (data : WordsAt s 436 [-8,3,1,2]) :
    Runs (window 1 2 4 436 258) text s 1237 (writes 258 89)
      (fun u => u 25 = 4 ∧ u 29 = 89 ∧ u 34 = 436 ∧ WordsAt u 436 [-8,3,1,2] ∧
        PairAt u 258 (1,67108864)) := by
  have words : fields wideNum = [-8,3,1,2] := by decide +kernel
  rw [← words] at data
  have path := runs (by decide : 257 < 436) (by decide : 257 < 258)
    (apart_disjoint (.inr (by decide +kernel))) args data
  rw [show entryBits wideNum = 4 by decide +kernel] at path
  apply path.result
  intro u _ h
  have kept := h.input
  rw [words] at kept
  have endp := h.cursor
  rw [output_length, show entryBits wideNum = 4 by decide +kernel] at endp
  have a := h.header.size
  have b := h.header.length
  have c := h.endpoints.1
  rw [show entryBits wideNum = 4 by decide +kernel] at a b c
  exact ⟨a,b,endp,kept,c⟩

def sample : Basis 2 1 := Matrix.of fun i _ =>
  if i.val = 0 then ⟨-3,4,by decide,by decide⟩ else ⟨0,1,by decide,by decide⟩

theorem sample_values :
    fields sample = [-3,4,0,1] ∧ entryBits sample = 3 ∧
    Grid.denomBits 2 1 3 = 11 ∧ Grid.matrixHeight 2 1 3 = 20 ∧
    count 2 1 3 = 41 ∧ ticks 2 1 3 = 723 ∧ wordBound 2 1 3 = 371 ∧
    reads 258 (fields sample) = [.read 261 1, .read 260 0, .read 259 4, .read 258 (-3)] := by
  refine ⟨by decide +kernel, by decide +kernel, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rw [show fields sample = [-3,4,0,1] by decide +kernel]
  rfl

/-- Only the required descriptors and input fields are installed. -/
noncomputable def fixture (s : Memory) : Memory :=
  let u := (((s.update 210 2).update 213 1).update 211 258).update 212 262
  (((u.update 258 (-3)).update 259 4).update 260 0).update 261 1

theorem sample_input (s : Memory) :
    Args 2 1 258 262 (fixture s) ∧ WordsAt (fixture s) 258 (fields sample) := by
  constructor
  · constructor <;> simp [fixture, Finsupp.update_apply]
  · rw [sample_values.1]
    simp [wordsAt_cons, fixture, Finsupp.update_apply]

/-- A live call at a nonzero PC with arbitrary counters, arbitrary scratch
and an unrestricted continuation. The last two stores are at 342 and 343. -/
theorem relocated (s : Memory) (time peak : ℕ) (rest : Program) :
    let P := List.replicate 17 (.halt : LinftySVP.Algorithm.Instr) ++ (code 17 ++ rest)
    let x : State := ⟨17, fixture s, false, time, peak⟩
    ∃ k z, k ≤ 723 ∧ run P k x = PMF.pure z ∧ z.pc = 113 ∧ z.halted = false ∧
      z.mem 25 = 3 ∧ z.mem 29 = 41 ∧ z.mem 34 = 344 ∧
      PairAt z.mem 262 (1,16777216) ∧ PairAt z.mem 264 (9,67108864) ∧
      PairAt z.mem 342 (9^40,2^104) ∧ z.mem 344 = s 344 ∧
      WordsAt z.mem 258 [-3,4,0,1] ∧ z.time ≤ time + 106076391 ∧
      z.peak ≤ max peak (space (fixture s) + 78275) ∧
      ∀ fuel, run P (k+fuel) x = run P fuel z := by
  intro P x
  have here : At P 17 (code 17) := (At.self P).right.left
  obtain ⟨args, data⟩ := sample_input s
  obtain ⟨log,z,h⟩ := placed_run (x := x) (by decide : 257 < 258) (by decide : 257 < 262)
    (apart_disjoint (.inl le_rfl)) args data rfl here
  have sz := sample_values.2.1
  have duration := h.cert.duration
  have cost := h.time
  have pk := h.peak
  have out := h.cert.out
  have ptr := out.cursor
  rw [output_length] at ptr
  rw [sz] at duration cost pk ptr
  have lastPair : PairAt z.mem 342 (term 2 1 (entryBits sample) 40) :=
    out.pair (i := 40) (by rw [sz]; decide)
  rw [sz, show term 2 1 3 40 = (9^40,2^104) by decide +kernel] at lastPair
  have kept := out.input
  rw [sample_values.1] at kept
  have after := h.cert.path.frame 344 (by rw [mem_writes, sz]; decide)
  have a := out.header.size
  have b := out.header.length
  have c := out.endpoints.1
  have next : PairAt z.mem 264 (term 2 1 (entryBits sample) 1) :=
    out.pair (i := 1) (by rw [sz]; decide)
  rw [sz] at a b c next
  refine ⟨log.length,z,duration,h.law,h.pc,h.live,a,b,ptr,c,next,lastPair,?_,kept,?_,?_,h.resume⟩
  · rw [after]
    simp [x,fixture,Finsupp.update_apply]
  · change z.time ≤ time + charge 344 113 371 723 at cost
    rwa [show charge 344 113 371 723 = 106076391 by decide +kernel] at cost
  · change z.peak ≤ max peak (space (fixture s) + extraSpace 344 371 41) at pk
    rwa [show extraSpace 344 371 41 = 78275 by decide +kernel] at pk

#print axioms zero_columns
#print axioms zero_rows
#print axioms zero_numerator
#print axioms reverse_adjacent
#print axioms relocated

end CVPRelease.GridRAM.Boundary
