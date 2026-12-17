import ExactCVP.ReleaseBatchSetupFixture

/-! End-to-end boundary cases in hosts with live continuations. -/
namespace CVPRelease.BatchSetup

open LinftySVP.Algorithm (Memory Program State loadBits run)
open LinftySVP.Algorithm.Structured (At)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis svpBits)
open MatVec (Mat)
open QueryRAM.Boundary (left)

/-- At the handoff, the decoder inputs still reside in their original registers.
The two save instructions have yet to run. -/
theorem save_site {H S : Program} {u : State} (site : Guest.Placed H u.pc (BatchPick.program u.pc S)) :
    H[u.pc]? = some (.const 15 0) ∧ H[u.pc+1]? = some (.add 14 228 15) := by
  have first := Compile.placed_left (Compile.placed_left site)
  rw [SVPBoost.save_code] at first
  exact ⟨first 0 (by decide), first 1 (by decide)⟩

namespace Boundary

theorem single_length : (svpBits (1 : Basis 1 1)).length = 16 := by
  rw [Wire.svpBits_length]
  decide +kernel

theorem signed_length : (svpBits Q).length = 64 := by
  change (CVPBase.Encoding.encode (Spec.basisFields Q)).length = _
  rw [normalized]
  decide +kernel

/-- Smallest rank and placement zero, with an unrelated continuation. -/
theorem minimum (old : ℕ → ℤ) :
    let H := program 0 ++ [.randBit 18, .halt]
    ∃ u t, Run H (single old) u t 258 259 1 1 1 (1 : Mat 1 1) (1 : Basis 1 1) ∧
      u.pc = 183 ∧ H[u.pc]? = some (.randBit 18) ∧
      u.mem 125 = 4 ∧ u.mem 126 = 266 ∧ u.mem 265 = 1 ∧
      u.mem 274 = 16 ∧ u.mem 216 = 291 ∧ u.mem 51 = 804 ∧ u.mem 52 = 805 := by
  intro H
  have site : At H (single old).pc (program (single old).pc) := by
    change At H 0 (program 0)
    intro i hi
    rw [Nat.zero_add, show H = program 0 ++ [.randBit 18, .halt] from rfl, List.getElem?_append_left hi]
  obtain ⟨u,t,h⟩ := placed (single_entry old) (QueryRAM.identity_fits 1 le_rfl) rfl le_rfl site
  have last : u.pc = (program 0).length := by rw [length]; exact h.pc
  have head := h.ready.encoded.source.header
  have copy := h.ready.desc.copy
  have one := h.ready.first
  have two := h.ready.second
  rw [single_length] at head copy one two
  refine ⟨u,t,h,h.pc,?_,h.ready.left,h.ready.ptr,?_,head,copy,one,two⟩
  · unfold H
    rw [last, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  · exact (h.ready.identity 0 0).trans (by decide)

def host (S : Program) : Program :=
  [.halt,.halt,.halt] ++ (program 3 ++ BatchPick.program 186 S) ++ [.halt]

theorem placed_image (S : Program) :
    At (host S) 3 (program 3 ++ BatchPick.program 186 S) := by
  intro i hi
  let pre : Program := [.halt,.halt,.halt]
  change (pre ++ (program 3 ++ BatchPick.program 186 S) ++ [.halt])[pre.length+i]? = _
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]

/-- n = 5 and r = 2 force the batch to use the original dimension for its eight shots. -/
structure SignedCase (old : ℕ → ℤ) (S : Program) (u : State) (t : ℕ) : Prop where
  setup : Run (host S) (rectangular old) u t 260 267 5 3 6 left Q
  start : BatchPick.Start 8572 314 379 4476 260 267 280 270 3 8 left Q u
  next : u.pc = 186
  saves : (host S)[u.pc]? = some (.const 15 0) ∧ (host S)[u.pc+1]? = some (.add 14 228 15)
  identity : Edge.TableAt u.mem 280 (1 : Mat 2 2)
  count : u.mem 125 = 8
  firstShot : u.mem 126 = 284
  gap : ∀ i, 284 ≤ i → i < 300 → u.mem i = 0
  fractions : WordsAt u.mem 300 [3,2,-1,2,1,1,2,3,-1,3,0,1,0,1]
  stream : ∀ i ≤ 64, u.mem (314+i) = loadBits (svpBits Q) i
  pointers : u.mem 51 = 8572 ∧ u.mem 52 = 8574 ∧ u.mem 216 = 379
  kept : ∀ j ≤ t, ∀ v ∈ (run (host S) j (rectangular old)).support,
    ∀ i, (i = 258 ∨ i = 259 ∨ i = 266 ∨ 241 ≤ i ∧ i < 256) → v.mem i = old i

theorem signed (old : ℕ → ℤ) (S : Program) : ∃ u t, SignedCase old S u t := by
  obtain ⟨u,t,h,site⟩ := before_batch (rectangular_entry old)
    QueryRAM.Boundary.signed_bounds.left rfl le_rfl (placed_image S)
  have pick := h.handoff
  have one := h.ready.first
  have two := h.ready.second
  have copy := h.ready.desc.copy
  rw [signed_length] at pick one two copy
  refine ⟨u,t,h,pick,h.pc,save_site site,h.ready.identity,h.ready.left,h.ready.ptr,
    h.ready.shots,?_,?_,⟨one,two,copy⟩,?_⟩
  · rw [← normalized]
    exact h.ready.encoded.output.fields
  · intro i hi
    exact h.ready.encoded.loaded i (by rw [signed_length]; exact hi)
  · intro j hj v hv i hi
    exact (h.preserve hj hv i (by omega)).trans (prior old i (by omega))

#print axioms host
#print axioms save_site
#print axioms minimum
#print axioms signed

end Boundary
end CVPRelease.BatchSetup
