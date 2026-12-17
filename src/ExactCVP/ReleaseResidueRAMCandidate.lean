import ExactCVP.ReleaseResidueRAMBoundary
import ExactCVP.ReleaseResidueRAMCost

/-! A valid height-zero example with a composite modulus, a negative
multiplier, an adjacent output buffer, and no initialization of scratch. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.ResidueRAM

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

namespace Boundary

def bin : NetTape.Bin 0 := ⟨0, by decide⟩
def offsetBits : NetTape.Bits (0+16) := fun _ => false
def negative : NetTape.Bits (0+1) := fun _ => true

/-- The two 16-bit halves are 1 and 2. The unused two bits are both set. -/
def halves : Tape 2 0 := fun i =>
  Nat.beq i.val 15 || Nat.beq i.val 30 || Nat.ble 32 i.val

theorem example_words : candidate bin offsetBits = 65536 ∧ multiplier bin negative = -1 := by
  decide

theorem example_width : width 2 65536 = 32 := by
  rw [width_eq _ (by decide)]
  decide

theorem example_value : raw 65536 halves = 65538 := by
  unfold raw sample
  rw [example_width]
  decide

/-- A concrete valid pair of bins produces the RAM words used by the same
request, including the sign of the multiplier. The count includes all 32 loads. -/
theorem composite {rows : ℕ} (A : Spec.Basis rows 2) (m : LinftySVP.Algorithm.Memory) :
    ∃ v u, Entry v 65536 258 292 halves ∧ (∀ a ∈ writes 292 2, v a = m a) ∧
      Ticket.Path (window 2 0 258 292) (writes 292 2) residueText v u 569
        (reads 258 65536 halves) ∧
      u 220 = 1 ∧ u 222 = -1 ∧ u 202 = 4294967296 ∧ u 201 = 32 ∧ u 203 = 65538 ∧
      u 292 = 2 ∧ u 293 = 1 ∧
      NetTape.atBins A 0 bin bin offsetBits halves negative =
        NetTape.request A (readBack 2 65536 292 u) (u 222) := by
  obtain ⟨v, e, flag, mul, dirty⟩ := mount m 65536 halves (-1)
  obtain ⟨u, path, out⟩ := residue_path (by decide) (by decide) layout.bounds e
  have count : ticks 65536 halves = 569 := by
    unfold ticks branchTicks
    rw [example_width, example_value]
    decide
  have alive := (path.frame 220 (layout.abi (by decide) (by decide))).trans flag
  have signed := (path.frame 222 (layout.abi (by decide) (by decide))).trans mul
  have plan := out.atBins (a := bin) (b := bin) (t := offsetBits) (sign := negative) A
    (by decide) (by decide) (signed.trans example_words.2.symm)
  obtain ⟨ok, cells⟩ := out.success (by rw [example_value]; decide)
  rw [count] at path
  rw [example_value] at ok cells
  refine ⟨v, u, e, dirty, path, alive, signed, out.total, ?_, ok, cells 0, cells 1, plan⟩
  rw [out.len, example_width]
  rfl

/-- A concrete live execution with dirty memory. The first unused tag would
be a one, and every one of the thirty trailing tags stays resident. -/
theorem placed_leading (m : LinftySVP.Algorithm.Memory) (a : ℤ) :
    ∃ s z : LinftySVP.Algorithm.State,
      (∀ k ∈ writes 292 2, s.mem k = m k) ∧
      LinftySVP.Algorithm.run image 121 s = PMF.pure z ∧ z.pc = 59 ∧ z.halted = false ∧
      z.mem 292 = 2 ∧ z.mem 293 = 1 ∧ z.mem 222 = a ∧ z.mem 220 = 1 ∧
      (∀ j, 262 ≤ j → j < 292 → z.mem j = 2) ∧
      Ticket.Executed image (writes 292 2) s 121 [(258,1),(259,2),(260,1),(261,2)] := by
  obtain ⟨v, e, flag, mul, dirty⟩ := mount m 3 leading a
  let s : LinftySVP.Algorithm.State := ⟨0, v, false, 0, 0⟩
  obtain ⟨z, f⟩ := residue_placed (s := s) (by decide) (by decide) layout.bounds e rfl
    (At.self image)
  obtain ⟨_, out⟩ := f.result.success (by decide)
  refine ⟨s, z, dirty, f.toPlaced.returned, f.pc, f.live, out 0, out 1,
    (f.toPlaced.frame _ (by simp)).trans mul, (f.toPlaced.frame _ (by simp)).trans flag,
    ?_, f.toPlaced.trace⟩
  intro j lo hi
  let i : Fin (Residue.budget 2 0 1) := ⟨j-258, by rw [tape_length]; omega⟩
  have h := Draw.tagged_ofFn_iff.mp f.result.tags i
  have hi0 : Nat.beq i.val 0 = false := by
    change (j-258 == 0) = false
    simp only [beq_eq_false_iff_ne]; omega
  have hi2 : Nat.beq i.val 2 = false := by
    change (j-258 == 2) = false
    simp only [beq_eq_false_iff_ne]; omega
  rw [show 258 + i.val = j by change 258 + (j-258) = j; omega, leading, hi0, hi2] at h
  exact h

#print axioms halves
#print axioms composite
#print axioms placed_leading

end Boundary

namespace Boundary

/-- Big-endian 0001, followed by arbitrary padding here set to one. -/
def threeZeros : Tape 2 0 := fun i => Nat.ble 3 i.val

theorem zero_extension {m : LinftySVP.Algorithm.Memory} (e : Entry m 4 258 292 threeZeros) :
    ∃ u, Ticket.Path (window 2 0 258 292) (writes 292 2) residueText m u 121
        [(258,1), (259,1), (260,1), (261,2)] ∧
      u 201 = 4 ∧ u 202 = 16 ∧ u 203 = 1 ∧ u 292 = 1 ∧ u 293 = 0 := by
  obtain ⟨u, path, r⟩ := residue_path (by decide) (by decide) layout.bounds e
  obtain ⟨ok, out⟩ := r.success (by decide)
  exact ⟨u, path, r.len, r.total, ok, out 0, out 1⟩

def plusTwo : NetTape.Bits (0+16) := fun i => Nat.beq i.val 14

theorem plusTwo_candidate : candidate bin plusTwo = 65538 := by decide

theorem reject_width : width 2 65538 = 33 := by
  rw [width_eq _ (by decide)]
  decide

theorem reject_raw : raw 65538 tooLarge = 8589934591 := by
  unfold raw sample
  rw [reject_width]
  decide

/-- A valid composite candidate can reject without deactivating the request.
All 33 prefix bits are one. The unused last tag is still present. -/
theorem placed_rejection {rows : ℕ} (A : Spec.Basis rows 2) (m : LinftySVP.Algorithm.Memory) :
    ∃ s z : LinftySVP.Algorithm.State,
      (∀ k ∈ writes 292 2, s.mem k = m k) ∧
      LinftySVP.Algorithm.run image 587 s = PMF.pure z ∧ z.pc = 59 ∧ z.halted = false ∧
      z.mem 201 = 33 ∧ z.mem 202 = 4295229444 ∧ z.mem 203 = 0 ∧
      z.mem 292 = 0 ∧ z.mem 293 = 0 ∧ z.mem 222 = -1 ∧ z.mem 220 = 1 ∧
      z.mem 291 = 2 ∧ (∀ v, ¬ Ticket.Loaded image s 587 291 v) ∧
      NetTape.atBins A 0 bin bin plusTwo tooLarge negative =
        NetTape.request A (readBack 2 65538 292 z.mem) (z.mem 222) := by
  obtain ⟨v, e, flag, mul, dirty⟩ := mount m 65538 tooLarge (-1)
  let s : LinftySVP.Algorithm.State := ⟨0, v, false, 0, 0⟩
  obtain ⟨z, f⟩ := residue_placed (s := s) (by decide) (by decide) layout.bounds e rfl
    (At.self image)
  have count : ticks 65538 tooLarge = 587 := by
    unfold ticks branchTicks
    rw [reject_width, reject_raw]
    decide
  have ret := f.toPlaced.returned
  rw [count] at ret
  obtain ⟨zero, digits⟩ := f.result.rejected (by rw [reject_raw]; decide)
  have signed := (f.toPlaced.frame 222 (by simp)).trans mul
  have plan := f.result.atBins (a := bin) (b := bin) (t := plusTwo) (sign := negative) A
    (by decide) (by decide) (signed.trans example_words.2.symm)
  have tail := Draw.tagged_ofFn_iff.mp f.result.tags ⟨33, by decide⟩
  refine ⟨s, z, dirty, ret, f.pc, f.live, ?_, f.result.total, zero, digits 0, digits 1, signed,
    (f.toPlaced.frame 220 (by simp)).trans flag, tail, ?_, plan⟩
  · rw [f.result.len, reject_width]
    rfl
  · intro value h
    rw [← count] at h
    have hit := (f.toPlaced.trace.loaded_iff _ _).mp h
    have bad := List.mem_map_of_mem (f := Prod.fst) hit
    rw [reads_addresses, reject_width, List.mem_range'_1] at bad
    exact (by decide : ¬(258 ≤ 291 ∧ 291 < 258+33)) bad

#print axioms plusTwo
#print axioms threeZeros
#print axioms zero_extension
#print axioms placed_rejection

end Boundary

end CVPRelease.ResidueRAM
