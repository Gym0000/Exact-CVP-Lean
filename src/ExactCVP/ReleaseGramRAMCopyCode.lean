import ExactCVP.ReleaseGramRAMRun

/-!
# Initialize the residual array with the input columns and target

Only registers 210, 211, 212 and 216 are read on entry. Register 214 is
initialized to one and doubles as the countdown decrement.
-/

namespace CVPRelease.GramRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column dot blend project)
open Edge (ExactRun Fits RowAt)
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits, Memory → Mem,
  Program → Prog, State → RamState, run → ramRun
open GramCore (Data)
open Edge (TableAt FitsTable)
open GramCore (Table step)
open LinftySVP.Algorithm.Structured.Op renaming eval → opEval, instruction → opInstruction,
  writeAddress → opWriteAddress
open RSA.Machine.Primitives

def copyInit : Ops :=
  [.const ⟨214, by decide⟩ 1,
   .add ⟨26, by decide⟩ ⟨216, by decide⟩ ⟨214, by decide⟩,
   .mul ⟨26, by decide⟩ ⟨26, by decide⟩ ⟨210, by decide⟩]

def copyOps : Ops :=
  [.sub ⟨26, by decide⟩ ⟨26, by decide⟩ ⟨214, by decide⟩,
   .add ⟨27, by decide⟩ ⟨212, by decide⟩ ⟨26, by decide⟩,
   .load ⟨27, by decide⟩ ⟨27, by decide⟩,
   .add ⟨22, by decide⟩ ⟨211, by decide⟩ ⟨26, by decide⟩,
   .store ⟨22, by decide⟩ ⟨27, by decide⟩]

def copyText : Text := .seq (block copyInit) (.whilePos ⟨26, by decide⟩ (block copyOps))
def fullText : Text := .seq copyText gramText
def fullProgram := code fullText

theorem full_size : (lowered fullText).size = 85 := rfl
theorem full_clean : coinFree (lowered fullText) = true := rfl

def copyTicks (m n : ℕ) := 3 + ((n+1)*m * (5+3) + 3)
def fullTicks (m n : ℕ) := copyTicks m n + gramTicks m n

def copyLocal : Finset ℕ := {22,26,27,214,256}
def copyWrites (p m n : ℕ) := copyLocal ∪ rg p ((n+1)*m)
def fullWrites (p m n : ℕ) := stageWrites p m (n+1)

theorem mem_copyLocal {a : ℕ} :
    a ∈ copyLocal ↔ a = 22 ∨ a = 26 ∨ a = 27 ∨ a = 214 ∨ a = 256 := by
  simp only [copyLocal, Finset.mem_insert, Finset.mem_singleton]

theorem copy_sub_full (p m n : ℕ) : copyWrites p m n ⊆ fullWrites p m n := by
  apply Finset.union_subset_union _ (Finset.Subset.refl _)
  intro a ha
  rw [mem_copyLocal] at ha
  rw [mem_stageLocal]
  omega

theorem gram_sub_full (p m n : ℕ) : gramWrites p m n ⊆ fullWrites p m n := by
  apply Finset.union_subset_union (Finset.Subset.refl _)
  intro a ha
  rw [mem_rg] at ha ⊢
  rw [Nat.succ_mul]
  omega

variable {W : Window} {s u : Mem} {p q m n w k : ℕ} {A : Data m n} {t : Column m}
  {T : Table m n}

theorem copyInit_exact (lay : GramLayout W p q m n) (dim : s 210 = (m : ℤ))
    (num : s 216 = (n : ℤ)) :
    ∃ u, ExactRun W (block copyInit) s u 3 copyLocal ∧
      u 214 = 1 ∧ u 26 = (((n+1)*m : ℕ) : ℤ) := by
  have room := lay.room
  have hn : ramBits (n : ℤ) ≤ addrBits W.hi := Nat.size_le_size lay.count
  have h1 : ramBits (1 : ℤ) ≤ addrBits W.hi := Nat.size_le_size (show 1 ≤ W.hi by omega)
  have plus := bits_add_bound _ _ hn h1
  change addrBits n ≤ addrBits W.hi at hn
  have bound := lay.pEnd
  rw [Nat.succ_mul] at bound
  have wm : addrBits m ≤ (W.env 0).width := address_word (i := m) (by omega)
  have safe : safeBlock W copyInit s := by
    simp [copyInit, safeBlock, safeOp, Named.Op.lower, opInstruction, opEval, operands,
      memoryAddresses, Finsupp.update_apply, num, dim, wm]
    simp only [Window.env, Nat.max_zero]
    omega
  have writes : writesIn copyLocal copyInit s := by
    simp [copyInit, writesIn, Named.Op.lower, opWriteAddress, mem_copyLocal]
  refine ⟨_, ExactRun.ofBlock copyInit safe writes, ?_, ?_⟩ <;>
    simp [copyInit, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, num, dim]

#print axioms fullProgram
#print axioms fullTicks
#print axioms copyInit_exact

/-- A real indirect load and store. No bound is placed on the old destination. -/
theorem copy_word (lay : GramLayout W p q m n) (hk : k < (n+1)*m)
    (one : s 214 = 1) (num : s 26 = ((k+1 : ℕ) : ℤ))
    (src : s 212 = (q : ℤ)) (dst : s 211 = (p : ℤ))
    (word : ramBits (s (q+k)) ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block copyOps) s u 5 (insert (p+k) copyLocal) ∧
      u 214 = 1 ∧ u 26 = (k : ℤ) ∧ u (p+k) = s (q+k) := by
  have lp := lay.pLow
  have lq := lay.qLow
  have pe := lay.pEnd
  have qe := lay.qEnd
  have wp : addrBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wq : addrBits q ≤ (W.env 0).width := address_word (i := q) (by omega)
  have wk : addrBits k ≤ (W.env 0).width := address_word (i := k) (by omega)
  have wc : ramBits ((k : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have w1 : ramBits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have ap : ramBits ((p : ℤ)+k) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have aq : ramBits ((q : ℤ)+k) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have ep : ((p : ℤ)+k).toNat = p+k := by omega
  have eq : ((q : ℤ)+k).toNat = q+k := by omega
  have q26 : q+k ≠ 26 := by omega
  have q27 : q+k ≠ 27 := by omega
  have safe : safeBlock W copyOps s := by
    simp [copyOps, safeBlock, safeOp, Named.Op.lower, opInstruction, opEval, operands,
      memoryAddresses, Finsupp.update_apply, one, num, src, dst, wp, wq, wk, wc, w1, ap, aq,
      ep, eq, q26, q27, word]
    omega
  have writes : writesIn (insert (p+k) copyLocal) copyOps s := by
    simp [copyOps, writesIn, Named.Op.lower, opWriteAddress, opEval, Finsupp.update_apply,
      num, one, dst, ep, mem_copyLocal]
  have p26 : 26 ≠ p+k := by omega
  have p214 : 214 ≠ p+k := by omega
  refine ⟨_, ExactRun.ofBlock copyOps safe writes, ?_, ?_, ?_⟩ <;>
    simp [copyOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
      one, num, src, dst, ep, eq, q26, q27, p26, p214]

#print axioms copy_word

end CVPRelease.GramRAM
