import ExactCVP.ReleaseAuxFinishLayout

/-! Saving the score descriptor and installing the actual eight words
for ForestArgs.emitArgs. Register 150 is read only. The source of the
old numerator is overwritten only after the eight stores have finished. -/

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
open TabSelect (digits)
open ForestArgs (emitArgs)

def repack : Ops :=
  [.const r[20] 0, .add r[140] r[144] r[20], .const r[142] 0,
   .add r[143] r[141] r[20], .add r[144] r[150] r[20],
   .const r[145] 6, .const r[147] 1, .const r[20] 8,
   .add r[113] r[113] r[20], .add r[146] r[113] r[142]]

def initText : Text := .seq save (block repack)
def initProgram (pc : ℕ) : Program := fragment ctl (lowered initText) pc
def repackWrites : Finset ℕ := {20,113,140,142,143,144,145,146,147}
def initWrites (F : ℕ) := touched F 8 ∪ repackWrites

/-- Canonical memory parameter for the subsequent Single contract.
It is the evaluation of the very same instruction blocks. -/
noncomputable def prepared (s : Memory) := evalBlock repack (effects put s 8)

theorem init_size : (lowered initText).size = 34 := rfl
theorem init_clean : coinFree (lowered initText) = true := rfl
theorem init_length (pc : ℕ) : (initProgram pc).length = 34 := by
  rw [initProgram, LinftySVP.Algorithm.Structured.fragment_length, init_size]

def initWindow (F l i w : ℕ) : Window := ⟨258,F+8,digits l + digits i + w,by decide⟩
def initAddress (F pc : ℕ) := digits F + digits pc + 8
def initLimit (F pc l i w : ℕ) := digits l + digits i + w + initAddress F pc + 2
def initClock (F pc l i w : ℕ) := (1 + 3*initAddress F pc + Nat.pow (initLimit F pc l i w + 1) 2)*34

theorem init_bounds (F pc l i w : ℕ) :
    ((initWindow F l i w).env (pc+34)).width ≤ initLimit F pc l i w ∧
    (initWindow F l i w).unit (pc+34)*34 ≤ initClock F pc l i w := by
  have ad : addressBits (max (F+8) (pc+34)) ≤ initAddress F pc := by
    have := TrimRAM.size_sum F 8
    have := TrimRAM.size_sum pc 34
    have : Nat.size 8 = 4 := by decide
    have : Nat.size 34 = 6 := by decide
    change Nat.size (max _ _) ≤ _
    rw [initAddress,TabSelect.digits_eq,TabSelect.digits_eq]
    rcases max_choice (F+8) (pc+34) with h|h <;> rw [h] <;> omega
  have width : ((initWindow F l i w).env (pc+34)).width ≤ initLimit F pc l i w :=
    Nat.add_le_add_right (Nat.add_le_add_left ad _) _
  exact ⟨width, Nat.mul_le_mul_right 34 (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left 3 ad) _)
    (Nat.pow_le_pow_left (Nat.add_le_add_right width 1) 2))⟩

variable {m l F i w : ℕ} {D : Problem m l} {s v : Memory}

structure Input (D : Problem m l) (F i : ℕ) (s : Memory) : Prop where
  src : D.Sources F s
  bank : TabAllocate.Durable (D.bases (F+8) F) D.c m l s
  ptr : s 113 = (F : ℤ)
  index : s 150 = (i : ℤ)

structure Installed (D : Problem m l) (F i : ℕ) (s v : Memory) : Prop where
  args : ForestArgs.Input (emitArgs D.c.n₀ l i (F+8)) v
  free : v 113 = ((F+8 : ℕ) : ℤ)
  saved : D.Saved F v
  kept : Kept F s v
  above : ∀ j, F+8 ≤ j → v j = s j
  copy : ∀ j < 8, v (F+j) = s (140+j)

theorem init_frame (hi : 265 ≤ F) (fr : SameOutside (initWrites F) s v) :
    Kept F s v ∧ ∀ j, F+8 ≤ j → v j = s j := by
  refine ⟨⟨?_,?_⟩,?_⟩ <;> intro j <;> intros <;> apply fr <;>
    simp only [initWrites,touched,repackWrites,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton,mem_rg] <;> omega

theorem repack_exact (hi : 265 ≤ F) (bank : TabAllocate.Durable (D.bases (F+8) F) D.c m l s)
    (ptr : s 113 = (F : ℤ)) (index : s 150 = (i : ℤ)) (rank : D.c.n₀.size ≤ w) :
    let v := evalBlock repack s
    Checked (initWindow F l i w) (block repack) s v 10 repackWrites ∧
      ForestArgs.Input (emitArgs D.c.n₀ l i (F+8)) v ∧ v 113 = ((F+8 : ℕ) : ℤ) := by
  let W := initWindow F l i w
  have hiW : W.hi = F+8 := rfl
  have widths : (W.env 0).width = l.size + i.size + w + addressBits (F+8) + 2 := by
    simp only [W,initWindow,Window.env,TabSelect.digits_eq,Nat.max_zero]
  have wn : addressBits D.c.n₀ ≤ (W.env 0).width :=
    rank.trans (by rw [widths]; omega)
  have wi : addressBits i ≤ (W.env 0).width := by change i.size ≤ _; omega
  have wl : addressBits l ≤ (W.env 0).width := by change l.size ≤ _; omega
  have wf : addressBits F ≤ (W.env 0).width := address_word (by omega)
  have endW : bits ((F : ℤ)+8) ≤ (W.env 0).width := by
    simpa using address_word (w := W) (i := F+8) le_rfl
  have four : 4 ≤ (W.env 0).width := address_word (i := 8) (by omega)
  have h6 : bits 6 = 3 := by decide
  have h8 : bits 8 = 4 := by decide
  have safe : safeBlock W repack s := by
    simp [repack,safeBlock,safeOp,lower,Op.instruction,Op.eval,operands,memoryAddresses,
      Finsupp.update_apply,bank.stride,bank.rank,ptr,index,wn,wi,wl,wf,endW]
    omega
  have wr : writesIn repackWrites repack s := by
    simp [repack,repackWrites,writesIn,lower,Op.writeAddress]
  refine ⟨Checked.blockRun _ safe wr,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩ <;>
    simp [repack,evalBlock,lower,Op.eval,Finsupp.update_apply,bank.stride,bank.rank,ptr,index,emitArgs]

theorem init_exact (h : Input D F i s) :
    Checked (initWindow F l i (D.width [])) initText s (prepared s) 34 (initWrites F) ∧
      Installed D F i s (prepared s) := by
  let W := initWindow F l i (D.width [])
  have high := h.src.high
  have stride : addressBits l ≤ (W.env 0).width := by
    simp only [W,initWindow,Window.env,TabSelect.digits_eq]
    change l.size ≤ _
    omega
  have data : D.width [] ≤ (W.env 0).width := by
    simp only [W,initWindow,Window.env]
    omega
  have fit := TabSelect.bounds_data D.c D.X D.y ([] : List (Coeff l))
  have bank := Problem.bank_iff.mp h.bank
  have bounds := Problem.fields_fit h.src bank (W := W) (Nat.le_add_right ..) stride fit data
  obtain ⟨stores,cp⟩ := save_exact (W := W) (by omega) le_rfl h.ptr bounds
  have fr (j : ℕ) (lo : 113 ≤ j) (up : j ≤ 150) : effects put s 8 j = s j :=
    stores.frame _ (by simp only [touched, Finset.mem_insert, mem_rg]; omega)
  have same := h.bank.keep (v := effects put s 8) (fun j lo up => fr j (by omega) (by omega))
  obtain ⟨pack,args,free⟩ := repack_exact high same
    ((fr 113 le_rfl (by decide)).trans h.ptr)
    ((fr 150 (by decide) le_rfl).trans h.index) fit.rank
  have both : Checked W initText s (prepared s) 34 (initWrites F) :=
    Checked.join stores pack
  obtain ⟨kept,above⟩ := init_frame high both.frame
  have copy (j : ℕ) (hj : j < 8) : prepared s (F+j) = s (140+j) :=
    (pack.frame _ (by simp only [repackWrites,Finset.mem_insert,Finset.mem_singleton];omega)).trans
      (cp j hj)
  exact ⟨both,args,free,⟨h.src.keep kept.old,Problem.copy_fields bank copy⟩,kept,above,copy⟩

theorem init_runs (h : Input D F i s) :
    Runs (initWindow F l i (D.width [])) initText s 34 (initWrites F) (Installed D F i s) :=
  (init_exact h).1.runs (init_exact h).2

#print axioms repack
#print axioms initText
#print axioms initProgram
#print axioms initClock
#print axioms init_exact
#print axioms init_runs
end CVPRelease.AuxFinish
