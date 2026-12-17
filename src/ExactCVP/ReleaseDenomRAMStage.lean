import ExactCVP.ReleaseDenomRAMPublic

/-!
# Moving the real parser result into disjoint high intervals

This optional caller computes l from the two dimensions. The physical
loader's array starts at 32 and can contain the compiler's control cell.
Read that cell only if it is a field, before the first control transfer.
The descriptor registers may themselves be source fields, so they are
installed only after the entire copy has completed.
-/

namespace CVPRelease.DenomRAM.Stage

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.RAM.Lib.Build (Trace)
open Edge (ExactRun)
open Spec (Basis cvpBits)

variable {W : Window} {m u : Memory} {l r n k : ℕ} {f : Fin (2*l) → ℤ}

def source (l : ℕ) := 258 + 2*l
def dest (l : ℕ) := source l + 2*l
def limit (l : ℕ) := dest l + l

def countOps : Ops :=
  [.const ⟨20, by decide⟩ 1,
   .mul ⟨21, by decide⟩ ⟨30, by decide⟩ ⟨31, by decide⟩,
   .add ⟨21, by decide⟩ ⟨21, by decide⟩ ⟨30, by decide⟩,
   .add ⟨22, by decide⟩ ⟨21, by decide⟩ ⟨21, by decide⟩,
   .const ⟨23, by decide⟩ 32]

def baseOps : Ops :=
  [.const ⟨24, by decide⟩ 258,
   .add ⟨24, by decide⟩ ⟨24, by decide⟩ ⟨22, by decide⟩,
   .const ⟨25, by decide⟩ 256,
   .const ⟨26, by decide⟩ 224,
   .sub ⟨27, by decide⟩ ⟨22, by decide⟩ ⟨26, by decide⟩]

def protect : Text :=
  .ifPos ⟨27, by decide⟩ (.atom (.load ⟨26, by decide⟩ ⟨25, by decide⟩)) .skip

def copyOps : Ops :=
  [.store ⟨25, by decide⟩ ⟨26, by decide⟩,
   .sub ⟨22, by decide⟩ ⟨22, by decide⟩ ⟨20, by decide⟩,
   .add ⟨27, by decide⟩ ⟨23, by decide⟩ ⟨22, by decide⟩,
   .load ⟨27, by decide⟩ ⟨27, by decide⟩,
   .add ⟨28, by decide⟩ ⟨24, by decide⟩ ⟨22, by decide⟩,
   .store ⟨28, by decide⟩ ⟨27, by decide⟩]

def argOps : Ops :=
  [.mul ⟨210, by decide⟩ ⟨21, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨211, by decide⟩ ⟨24, by decide⟩ ⟨20, by decide⟩,
   .add ⟨212, by decide⟩ ⟨24, by decide⟩ ⟨21, by decide⟩,
   .add ⟨212, by decide⟩ ⟨212, by decide⟩ ⟨21, by decide⟩]

def staging : Text :=
  .seq (.seq (.seq (block countOps) (block baseOps)) protect)
    (.seq (.whilePos ⟨22, by decide⟩ (block copyOps)) (block argOps))

def caller : Text := .seq staging denomText

theorem caller_clean : RSA.Machine.Primitives.coinFree (lowered caller) = true := rfl
theorem staging_size : (lowered staging).size = 29 := rfl
theorem caller_size : (lowered caller).size = 59 := rfl

def bankWrites : Finset ℕ := rg 20 9
def work : Finset ℕ := bankWrites ∪ {256}
def area (l : ℕ) := work ∪ rg (source l) (2*l)
def touched (l : ℕ) := area l ∪ {210,211,212}
def allWrites (l : ℕ) := touched l ∪ writes (dest l) l

def saveTicks (l : ℕ) : ℕ := if 224 < 2*l then 2 else 3
def moveTicks (l : ℕ) := (5+5+saveTicks l) + (2*l*(6+3)+3+4)
def callerTicks (l : ℕ) := moveTicks l + ticks l

theorem caller_linear (l : ℕ) : callerTicks l ≤ 40*l + 30 := by
  rw [callerTicks, ticks_eq, moveTicks, saveTicks]
  split <;> omega

theorem mem_work {a : ℕ} : a ∈ work ↔ (20 ≤ a ∧ a ≤ 28) ∨ a = 256 := by
  simp only [work, bankWrites, Finset.mem_union, mem_rg, Finset.mem_singleton]
  omega

theorem mem_area {a : ℕ} : a ∈ area l ↔
    ((20 ≤ a ∧ a ≤ 28) ∨ a = 256) ∨ (source l ≤ a ∧ a < dest l) := by
  rw [area, Finset.mem_union, mem_work, mem_rg, dest]

theorem ctrl : ctl ∈ work := by decide

theorem layout (room : limit l ≤ W.hi) : Layout W (source l) (dest l) l := by
  refine ⟨by unfold source; omega, by unfold dest source; omega, ?_, room, ?_⟩
  · unfold limit dest at room
    omega
  · exact apart_disjoint (.inl le_rfl)

structure Counts (m : Memory) (l k : ℕ) : Prop where
  one : m 20 = 1
  length : m 21 = (l : ℤ)
  count : m 22 = (k : ℤ)
  low : m 23 = 32

structure Registers (m : Memory) (l k : ℕ) : Prop extends Counts m l k where
  high : m 24 = (source l : ℤ)
  slot : m 25 = 256

structure Source (m : Memory) (f : Fin (2*l) → ℤ) : Prop where
  atWord : ∀ i : Fin (2*l), m (32+i.val) = f i

structure Copying (W : Window) (f : Fin (2*l) → ℤ) (k : ℕ) (m : Memory) : Prop where
  regs : Registers m l k
  narrow : bits (m 26) ≤ (W.env 0).width
  saved : ∀ i : Fin (2*l), 32+i.val = 256 → m 26 = f i
  original : ∀ i : Fin (2*l), 32+i.val ≠ 256 → m (32+i.val) = f i
  copied : ∀ i : Fin (2*l), k ≤ i.val → m (source l+i.val) = f i

theorem count_exact (room : limit (r*n+r) ≤ W.hi)
    (height : m 30 = (r : ℤ)) (rank : m 31 = (n : ℤ))
    (wn : n.size ≤ W.width) :
    ∃ u, ExactRun W (block countOps) m u 5 bankWrites ∧ Counts u (r*n+r) (2*(r*n+r)) := by
  unfold limit dest source at room
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have low : bits (32 : ℤ) ≤ (W.env 0).width := address_word (i := 32) (by omega)
  have wr : addressBits r ≤ (W.env 0).width := address_word (i := r) (by omega)
  have wc : addressBits n ≤ (W.env 0).width := by
    change n.size ≤ W.width + addressBits (max W.hi 0) + 2
    omega
  have rect : bits ((r : ℤ) * n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have wl : bits ((r : ℤ)*n+r) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add]
    exact address_word (by omega)
  have safe : safeBlock W countOps m := by
    simp [countOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      operands, memoryAddresses, Finsupp.update_apply, height, rank, one, low, wr, wc, rect, wl]
    omega
  have wrs : writesIn bankWrites countOps m := by
    simp [countOps, writesIn, Named.Op.lower, writeAddress, bankWrites, mem_rg]
  refine ⟨_, ExactRun.ofBlock countOps safe wrs, ?_⟩
  constructor <;> simp [countOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    height, rank, two_mul]

theorem base_exact (room : limit l ≤ W.hi) (h : Counts m l (2*l)) :
    ∃ u, ExactRun W (block baseOps) m u 5 bankWrites ∧ Registers u l (2*l) ∧
      u 26 = 224 ∧ u 27 = ((2*l : ℕ) : ℤ) - 224 := by
  unfold limit dest source at room
  have a : bits (258 : ℤ) ≤ (W.env 0).width := address_word (i := 258) (by omega)
  have b : bits (256 : ℤ) ≤ (W.env 0).width := address_word (i := 256) (by omega)
  have c : bits (224 : ℤ) ≤ (W.env 0).width := address_word (i := 224) (by omega)
  have wc : bits (m 22) ≤ (W.env 0).width := by rw [h.count]; exact address_word (by omega)
  have safe : safeBlock W baseOps m := by
    simp [baseOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      operands, memoryAddresses, Finsupp.update_apply, a, b, c, wc]
    omega
  have wr : writesIn bankWrites baseOps m := by
    simp [baseOps, writesIn, Named.Op.lower, writeAddress, bankWrites, mem_rg]
  refine ⟨_, ExactRun.ofBlock baseOps safe wr, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp [baseOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, source,
      h.one, h.length, h.count, h.low]

#print axioms staging
#print axioms caller
#print axioms count_exact
#print axioms base_exact

end CVPRelease.DenomRAM.Stage
