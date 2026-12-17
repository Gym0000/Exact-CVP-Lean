import ExactCVP.ReleaseLinkRateBasic

/-!
# A fixed journaled copy block

Register 227 holds the source base, 226 the remaining count, and 221 the
current index. The six instructions after address preparation are exactly
the library rendering of Guest.logWrite. No register holds a time bound.
-/

namespace CVPRelease.LinkRate

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose Guest

def prepOps : Ops :=
  let b : Fin 256 := ⟨220, by decide⟩
  let j : Fin 256 := ⟨221, by decide⟩
  let one : Fin 256 := ⟨222, by decide⟩
  let dst : Fin 256 := ⟨223, by decide⟩
  let word : Fin 256 := ⟨224, by decide⟩
  let ptr : Fin 256 := ⟨225, by decide⟩
  let count : Fin 256 := ⟨226, by decide⟩
  let src : Fin 256 := ⟨227, by decide⟩
  [.add ptr src j, .load word ptr, .sub count count one, .add dst j j, .add dst b dst]

def copyOps : Ops := prepOps ++ Address.writerOps

def copyText : Text := block copyOps

theorem copy_length : copyOps.length = 11 := rfl

theorem copy_fragment (pc : ℕ) :
    fragment ctl (lowered copyText) pc =
      [.add 225 227 221, .load 224 225, .sub 226 226 222,
       .add 223 221 221, .add 223 220 223] ++ logWrite := rfl

theorem copy_coinFree : RSA.Machine.Primitives.coinFree (lowered copyText) = true := rfl

def prepCost (B src j k : ℕ) (v : ℤ) : ℕ :=
  (25 + addressBits src + addressBits j) + (17 + addressBits (src+j) + bits v) +
    (25 + addressBits (k+1) + 1) + (25 + addressBits j + addressBits j) +
    (25 + addressBits B + addressBits (2*j))

def copyCost (B src j k : ℕ) (v : ℤ) : ℕ :=
  prepCost B src j k v + Log.charge B j j v

variable {B src j k : ℕ} {m g : Memory} {v : ℤ}

noncomputable def prepared (B src j k : ℕ) (v : ℤ) (m : Memory) : Memory :=
  (((m.update 225 (↑(src+j : ℕ))).update 224 v).update 226 (k : ℤ)).update 223 (data B j)

noncomputable def copied (B src j k : ℕ) (v : ℤ) (m : Memory) : Memory :=
  Address.writerMem B (List.range j) (prepared B src j k v m) j v

/-- The source is read after the pointer store. No assumption is needed
on the previous contents of 223, 224, 225 or either indirect destination. -/
structure CopyArgs (B src j k : ℕ) (v : ℤ) (m : Memory) : Prop where
  high : 257 ≤ B
  regs : Regs B j m
  start : m 227 = (src : ℤ)
  count : m 226 = (↑(k+1 : ℕ))
  apart : src + j ≠ 225
  read : m (src+j) = v

theorem prep_eval (h : CopyArgs B src j k v m) :
    evalBlock prepOps m = prepared B src j k v m := by
  have dbl : (j:ℤ) + j = 2 * (j:ℤ) := by omega
  have addr : ((src:ℤ) + j).toNat = src+j := by omega
  simp [prepOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    h.start, h.count, h.regs.1, h.regs.2.1, h.regs.2.2, addr, h.apart, h.read, dbl, prepared, data]

theorem prep_charge (h : CopyArgs B src j k v m) :
    Address.blockCharge prepOps m = prepCost B src j k v := by
  have dbl : (j:ℤ) + j = ↑(2*j : ℕ) := by omega
  have addr : (src:ℤ) + j = ↑(src+j : ℕ) := by omega
  simp only [prepOps, Address.blockCharge, Named.Op.lower, Op.instruction, Op.eval,
    Finsupp.update_apply, instructionCost, FasterSVP.RAM.Instr.cost, bank_address_zero]
  simp [h.start, h.count, h.regs.1, h.regs.2.1, h.regs.2.2, h.apart, h.read,
    show ((src:ℤ) + j).toNat = src+j by omega]
  rw [addr, dbl, show (k:ℤ) + 1 = ↑(k+1 : ℕ) by omega]
  change (25 + addressBits src + addressBits j) + (17 + addressBits (src+j) + bits v +
    (25 + addressBits (k+1) + 1 + (25 + addressBits j + addressBits j +
    (25 + addressBits B + addressBits (2*j) + 0)))) = _
  unfold prepCost
  omega

private theorem charge_append (a b : Ops) (m : Memory) :
    Address.blockCharge (a ++ b) m =
      Address.blockCharge a m + Address.blockCharge b (evalBlock a m) := by
  induction a generalizing m with
  | nil => simp [Address.blockCharge, evalBlock]
  | cons op a ih =>
    rw [List.cons_append, Address.blockCharge, Address.blockCharge, evalBlock, ih, Nat.add_assoc]

private theorem writes_append {a b : Ops} {E D : Finset ℕ}
    (ha : writesIn E a m) (hb : writesIn D b (evalBlock a m)) :
    writesIn (E ∪ D) (a ++ b) m := by
  induction a generalizing m with
  | nil =>
    change writesIn D b m at hb
    induction b generalizing m with
    | nil => trivial
    | cons op b ih => exact ⟨Finset.mem_union_right _ hb.1, ih trivial hb.2⟩
  | cons op a ih => exact ⟨Finset.mem_union_left _ ha.1, ih ha.2 hb⟩

theorem prepared_regs (h : CopyArgs B src j k v m) :
    Regs B (List.range j).length (prepared B src j k v m) := by
  simpa [prepared, Guest.Regs, Finsupp.update_apply] using h.regs

/-- Full fixed-text certificate with the exact instruction sum. The
existential window is inferred from the actual operands. -/
theorem copy_runs (h : CopyArgs B src j k v m) :
    ∃ w, safeBlock w copyOps m ∧ Address.blockCharge copyOps m = copyCost B src j k v ∧
      Runs w copyText m 11 (Address.completeWrites B j j) (fun u => u = copied B src j k v m) := by
  have det : ∀ op ∈ copyOps, ∀ r, op.lower bank 0 ≠ .fairBit r := by
    simp [copyOps, prepOps, Address.writerOps, Named.Op.lower]
  obtain ⟨w, safe⟩ := Address.block_window copyOps m det
  have regs := prepared_regs h
  have dst : prepared B src j k v m 223 = data B j := by simp [prepared]
  have val : prepared B src j k v m 224 = v := by simp [prepared]
  obtain ⟨writes, effect⟩ := Address.writer_eval h.high regs dst val
  have bill := Address.writer_charge h.high regs dst val
  rw [List.length_range] at writes bill
  have first : writesIn {223,224,225,226} prepOps m := by
    simp [prepOps, writesIn, Named.Op.lower, Op.writeAddress]
  refine ⟨w,safe,?_,Runs.block copyOps safe ?_ ?_⟩
  · rw [copyOps, charge_append, prep_charge h, prep_eval h, bill, copyCost]
    rfl
  · exact writes_append first ((prep_eval h).symm ▸ writes)
  · change evalBlock Address.writerOps (evalBlock prepOps m) = _
    rw [prep_eval h]
    exact effect

theorem copy_placed {H : Program} {s : State} (h : CopyArgs B src j k v s.mem)
    (live : s.halted = false) (pl : Placed H s.pc (fragment ctl (lowered copyText) s.pc)) :
    ∃ t, Alu.Execution H s t 11 (copyCost B src j k v) (Address.completeWrites B j j) ∧
      t.mem = copied B src j k v s.mem ∧
      SameOutside (Address.completeWrites B j j) s.mem t.mem ∧
      PrefixIn copyText s.mem 11 (Address.completeWrites B j j) := by
  obtain ⟨_,safe,charge,cert⟩ := copy_runs h
  exact Alu.run_certified safe charge cert live pl

end CVPRelease.LinkRate
