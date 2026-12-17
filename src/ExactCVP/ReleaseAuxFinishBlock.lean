import ExactCVP.ReleaseAuxFinishOperands

/-! Eight fixed stores and eight fixed loads. The address scratch is initialized
at each instruction triple. In particular the old contents of the destination,
including the entire low bank on return, are immaterial. -/

namespace CVPRelease.AuxFinish

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt RowAt)
open Spec (Basis Coeff)
open ForestLoop (Batch cursor)

open LinftySVP.Algorithm.Structured (Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)

/-- The only offsets used by the two texts are zero through seven. -/
def port (i : ℕ) : Fin 256 := ⟨(140+i)%256, Nat.mod_lt _ (by decide)⟩

def put (i : ℕ) : Ops :=
  [.const r[20] i, .add r[20] r[113] r[20], .store r[20] (port i)]

def get (i : ℕ) : Ops :=
  [.const r[20] ((8-i : ℕ) : ℤ), .sub r[20] r[118] r[20], .load (port i) r[20]]

def series (f : ℕ → Ops) : ℕ → Text
  | 0 => block []
  | i+1 => .seq (series f i) (block (f i))

/-- Memory effect of the fixed instruction triples. -/
noncomputable def effects (f : ℕ → Ops) (s : Memory) : ℕ → Memory
  | 0 => s
  | i+1 => evalBlock (f i) (effects f s i)

def save : Text := series put 8
def restore : Text := series get 8
def touched (p n : ℕ) : Finset ℕ := insert 20 (rg p n)

theorem save_size : (lowered save).size = 24 := rfl
theorem restore_size : (lowered restore).size = 24 := rfl
theorem save_clean : coinFree (lowered save) = true := rfl
theorem restore_clean : coinFree (lowered restore) = true := rfl

variable {W : Window} {F n i : ℕ} {s : Memory}

theorem put_exact (hi : 257 ≤ F) (last : F+8 ≤ W.hi) (off : i < 8)
    (ptr : s 113 = (F : ℤ)) (fit : bits (s (140+i)) ≤ (W.env 0).width) :
    let v := evalBlock (put i) s
    Checked W (block (put i)) s v 3 {20, F+i} ∧ v (F+i) = s (140+i) := by
  have reg : (port i).val = 140+i := Nat.mod_eq_of_lt (by omega)
  have nat : ((F : ℤ)+i).toNat = F+i := by omega
  have small : 140+i ≠ 20 := by omega
  have wi : addressBits i ≤ (W.env 0).width := address_word (by omega)
  have wf : addressBits F ≤ (W.env 0).width := address_word (by omega)
  have addr : bits ((F : ℤ)+i) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have safe : safeBlock W (put i) s := by
    simp [put, safeBlock, safeOp, lower, Op.instruction, Op.eval, operands, memoryAddresses,
      Finsupp.update_apply, reg, ptr, small, fit, wi, wf, addr]
    omega
  have wr : writesIn {20, F+i} (put i) s := by
    simp [put, writesIn, lower, Op.writeAddress, Op.eval, Finsupp.update_apply, ptr, nat]
  refine ⟨Checked.blockRun _ safe wr, ?_⟩
  simp [put, evalBlock, lower, Op.eval, Finsupp.update_apply, ptr, reg, small, nat]

theorem get_exact (hi : 257 ≤ F) (last : F+8 ≤ W.hi) (off : i < 8)
    (ptr : s 118 = ((F+8 : ℕ) : ℤ)) (fit : bits (s (F+i)) ≤ (W.env 0).width) :
    let v := evalBlock (get i) s
    Checked W (block (get i)) s v 3 {20, 140+i} ∧ v (140+i) = s (F+i) := by
  have reg : (port i).val = 140+i := Nat.mod_eq_of_lt (by omega)
  have nat : ((F : ℤ)+i).toNat = F+i := by omega
  have small : F+i ≠ 20 := by omega
  have wi : addressBits (8-i) ≤ (W.env 0).width := address_word (by omega)
  have wf : bits ((F : ℤ)+8) ≤ (W.env 0).width := by
    simpa using address_word last
  have eq : (F : ℤ)+8-↑(8-i : ℕ) = ↑(F+i : ℕ) := by omega
  have addr : bits ((F : ℤ)+i) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have safe : safeBlock W (get i) s := by
    simp [get, safeBlock, safeOp, lower, Op.instruction, Op.eval, operands, memoryAddresses,
      Finsupp.update_apply, reg, ptr, small, fit, wi, wf, addr, eq, nat]
    omega
  have wr : writesIn {20, 140+i} (get i) s := by
    simp [get, writesIn, lower, Op.writeAddress, reg]
  refine ⟨Checked.blockRun _ safe wr, ?_⟩
  simp [get, evalBlock, lower, Op.eval, Finsupp.update_apply, ptr, reg, eq, small, nat]

/-- Composing the triples keeps the individual write sets available for
proving the old copies remain in place. -/
theorem series_exact {f : ℕ → Ops} {src dst : ℕ} (hd : 20 < dst)
    (one : ∀ i < 8, ∀ u, SameOutside (touched dst i) s u →
      let v := evalBlock (f i) u
      Checked W (block (f i)) u v 3 {20, dst+i} ∧ v (dst+i) = s (src+i))
    (hn : n ≤ 8) :
    let v := effects f s n
    Checked W (series f n) s v (n*3) (touched dst n) ∧
      ∀ i < n, v (dst+i) = s (src+i) := by
  induction n with
  | zero => exact ⟨Checked.blockRun [] trivial trivial, by simp⟩
  | succ n ih =>
    obtain ⟨first, prior⟩ := ih (by omega)
    obtain ⟨last, val⟩ := one n hn _ first.frame
    have sub : touched dst n ∪ {20, dst+n} ⊆ touched dst (n+1) := by
      intro j
      simp only [touched, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]
      omega
    rw [Nat.succ_mul]
    refine ⟨(Checked.join first last).grow sub, ?_⟩
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
    · exact val
    · exact (last.frame _ (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)).trans
        (prior j lt)

theorem save_exact (hi : 257 ≤ F) (last : F+8 ≤ W.hi) (ptr : s 113 = (F : ℤ))
    (fit : ∀ i < 8, bits (s (140+i)) ≤ (W.env 0).width) :
    let v := effects put s 8
    Checked W save s v 24 (touched F 8) ∧ ∀ i < 8, v (F+i) = s (140+i) := by
  apply series_exact (by omega) _ le_rfl
  intro i off u fr
  have p := (fr 113 (by simp only [touched, Finset.mem_insert, mem_rg]; omega)).trans ptr
  have h := fr (140+i) (by simp only [touched, Finset.mem_insert, mem_rg]; omega)
  rw [← h]
  exact put_exact hi last off p (by rw [h]; exact fit i off)

theorem restore_exact (hi : 257 ≤ F) (last : F+8 ≤ W.hi) (ptr : s 118 = ((F+8 : ℕ) : ℤ))
    (fit : ∀ i < 8, bits (s (F+i)) ≤ (W.env 0).width) :
    ∃ v, Checked W restore s v 24 (touched 140 8) ∧ ∀ i < 8, v (140+i) = s (F+i) := by
  refine ⟨effects get s 8, ?_⟩
  apply series_exact (by decide) _ le_rfl
  intro i off u fr
  have p := (fr 118 (by simp only [touched, Finset.mem_insert, mem_rg]; omega)).trans ptr
  have h := fr (F+i) (by simp only [touched, Finset.mem_insert, mem_rg]; omega)
  rw [← h]
  exact get_exact hi last off p (by rw [h]; exact fit i off)

#print axioms save
#print axioms restore
#print axioms save_exact
#print axioms restore_exact
end CVPRelease.AuxFinish
