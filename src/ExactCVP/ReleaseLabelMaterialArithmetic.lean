import ExactCVP.ReleaseLabelMaterialMemory

namespace CVPRelease.LabelMaterial

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {W : Window} {s : Memory} {k w : ℕ}

/-- Initialize a dimension countdown and clear the accumulator. -/
def init (dim : Fin 256) : Ops :=
  [.mul ⟨238, by decide⟩ dim ⟨231, by decide⟩, .const ⟨239, by decide⟩ 0]

def down : Ops := [.sub ⟨238, by decide⟩ ⟨238, by decide⟩ ⟨231, by decide⟩]

/-- Inputs in 240 through 242. Compute both signed combinations, then
append the Euclidean remainder of the difference to register 239. -/
def combine : Ops :=
  [.sub ⟨243, by decide⟩ ⟨240, by decide⟩ ⟨241, by decide⟩,
   .add ⟨244, by decide⟩ ⟨240, by decide⟩ ⟨241, by decide⟩,
   .add ⟨244, by decide⟩ ⟨244, by decide⟩ ⟨242, by decide⟩,
   .const ⟨245, by decide⟩ 2,
   .emod ⟨245, by decide⟩ ⟨243, by decide⟩ ⟨245, by decide⟩,
   .add ⟨239, by decide⟩ ⟨239, by decide⟩ ⟨239, by decide⟩,
   .add ⟨239, by decide⟩ ⟨239, by decide⟩ ⟨245, by decide⟩]

def inner : Finset ℕ := insert 256 (rg 238 9)

theorem mem_inner {a : ℕ} : a ∈ inner ↔ a = 256 ∨ (238 ≤ a ∧ a < 247) := by
  rw [inner, Finset.mem_insert, mem_rg]

theorem init_exact (dim : Fin 256) (room : 256 < W.hi) (lim : k ≤ W.hi)
    (one : s 231 = 1) (val : s dim.val = (k : ℤ)) :
    ∃ z, ExactRun W (block (init dim)) s z 2 inner ∧ z 238 = (k : ℤ) ∧ z 239 = 0 := by
  have wk : addressBits k ≤ (W.env 0).width := address_word lim
  have w1 : bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have w0 : bits 0 ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W (init dim) s := by
    simp [init, safeBlock, safeOp, Named.Op.lower, instruction, operands, memoryAddresses,
      one, val, wk, w1, w0]
    omega
  have wr : writesIn inner (init dim) s := by
    simp [init, writesIn, Named.Op.lower, writeAddress, mem_inner]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_, ?_⟩ <;>
    simp [init, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, val, one]

theorem down_exact (room : 256 < W.hi) (lim : k < W.hi)
    (one : s 231 = 1) (val : s 238 = ((k+1 : ℕ) : ℤ)) :
    ∃ z, ExactRun W (block down) s z 1 {238} ∧ z 238 = (k : ℤ) := by
  have wk : bits ((k : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word lim
  have w1 : bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W down s := by
    simp [down, safeBlock, safeOp, Named.Op.lower, instruction, operands, memoryAddresses,
      one, val, wk, w1]
    omega
  have wr : writesIn {238} down s := by
    simp [down, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  simp [down, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, val, one]

theorem combine_exact {a b c v : ℤ} (room : 256 < W.hi) (wide : w+2 ≤ (W.env 0).width)
    (x : s 240 = a) (y : s 241 = b) (h : s 242 = c) (acc : s 239 = v)
    (hx : bits a ≤ w) (hy : bits b ≤ w) (hh : bits c ≤ w)
    (hv : bits v + 1 ≤ (W.env 0).width) :
    ∃ z, ExactRun W (block combine) s z 7 {239,243,244,245} ∧
      z 243 = a-b ∧ z 244 = a+b+c ∧ z 239 = 2*v + (a-b)%2 := by
  have ab := bits_add_bound _ _ hx hy
  have sub := bits_sub_bound _ _ hx hy
  have dbl := bits_add_bound v v (L := bits v) le_rfl le_rfl
  have rem : bits ((a-b)%2) ≤ 1 := by
    have : (a-b)%2 = 0 ∨ (a-b)%2 = 1 := by omega
    rcases this with e | e <;> rw [e] <;> decide
  have two : bits 2 = 2 := by decide
  have safe : safeBlock W combine s := by
    simp [combine, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, x, y, h, acc, two]
    omega
  have wr : writesIn {239,243,244,245} combine s := by
    simp [combine, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_, ?_, ?_⟩ <;>
    simp [combine, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, x, y, h, acc, two_mul]

#print axioms combine
#print axioms combine_exact

end CVPRelease.LabelMaterial
