import ExactCVP.ReleaseInstallInit

/-!
# Fetching the next word

Logical offset zero uses exactly the same address calculation as a tag.
The physical destination is reconstructed from F and the journal length.
Register 229 holds the number of words strictly after this one.
-/

namespace CVPRelease.Install

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose CVPRelease.Guest


/-- These five instructions never inspect the destination. -/
def prepOps : Ops :=
  [.add ⟨227, by decide⟩ ⟨228, by decide⟩ ⟨221, by decide⟩,
   .load ⟨224, by decide⟩ ⟨227, by decide⟩,
   .add ⟨223, by decide⟩ ⟨221, by decide⟩ ⟨221, by decide⟩,
   .add ⟨223, by decide⟩ ⟨220, by decide⟩ ⟨223, by decide⟩,
   .sub ⟨229, by decide⟩ ⟨226, by decide⟩ ⟨221, by decide⟩]

def prepText : Text := block prepOps

def prepCode : Program :=
  [.add 227 228 221, .load 224 227, .add 223 221 221, .add 223 220 223, .sub 229 226 221]

theorem prep_lower (pc : ℕ) : fragment ctl (lowered prepText) pc = prepCode := rfl

noncomputable section

variable {F p i : ℕ} {x : List Bool} {m : Memory} {s : State} {H : Program}

/-- The part already installed, indexed by the number of committed stores. -/
def copied (x : List Bool) (i : ℕ) : Memory := (loadBits x).filter (fun a => a < i)

theorem copied_zero (x : List Bool) : copied x 0 = 0 := by
  ext a
  simp [copied]

theorem copied_succ (x : List Bool) (i : ℕ) :
    copied x (i+1) = (copied x i).update i (loadBits x i) := by
  ext a
  simp only [copied, Finsupp.filter_apply, Finsupp.update_apply]
  rcases lt_trichotomy a i with h | rfl | h
  · rw [ite_eq_left (by omega), ite_eq_right h.ne, ite_eq_left h]
  · simp
  · rw [ite_eq_right (by omega), ite_eq_right h.ne', ite_eq_right (by omega)]

theorem copied_all (x : List Bool) : copied x (x.length+1) = loadBits x := by
  ext a
  rw [copied, Finsupp.filter_apply]
  split
  · rfl
  · rename_i h
    by_contra hn
    exact h (Finset.mem_range.mp (loadBits_support_subset x (Finsupp.mem_support_iff.mpr (Ne.symm hn))))

structure Front (F p : ℕ) (x : List Bool) (i : ℕ) (m : Memory) : Prop
    extends Cursor F p x i m where
  image : Image F (copied x i) (List.range i) m

theorem front_zero (cur : Cursor F p x 0 m) (clean : Clean F m) : Front F p x 0 m := by
  refine ⟨cur, ?_⟩
  rw [copied_zero]
  exact clean_empty clean

structure Prepared (F p : ℕ) (x : List Bool) (i : ℕ) (m : Memory) : Prop
    extends Front F p x i m where
  dest : m 223 = (data F i : ℤ)
  value : m 224 = loadBits x i
  more : m 229 = ((x.length - i : ℕ) : ℤ)

theorem payload_bits (h : Layout F p x m) (hi : i ≤ x.length) :
    bits (loadBits x i) ≤ addressBits F := by
  have hn := h.fits
  have hF := h.high
  cases i with
  | zero =>
    rw [loadBits_header]
    exact cast_bits_le (by omega)
  | succ i =>
    have ix : i < x.length := hi
    rw [Nat.add_comm, loadBits_bit x ⟨i, ix⟩]
    split
    · exact cast_bits_le (n := 2) (by omega)
    · exact cast_bits_le (n := 1) (by omega)

theorem width_of_le {a : ℕ} (ha : a ≤ 3*F+1) :
    addressBits a ≤ ((win F).env 0).width := word ha

theorem prep_safe (h : Cursor F p x i m) (hi : i ≤ x.length) :
    safeBlock (win F) prepOps m := by
  have hn := h.fits
  have hp := h.low
  have hF := h.high
  have w (a : ℕ) (ha : a ≤ 3*F+1) := width_of_le (F := F) (a := a) ha
  have hw := (payload_bits h.toLayout hi).trans (w F (by omega))
  have reg : 229 < (win F).hi := by change 229 < 3*F+1; omega
  have src : p+i < (win F).hi := by change p+i < 3*F+1; omega
  simp [prepOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, memoryAddresses,
    operands, Op.eval, Finsupp.update_apply, h.ptr, h.regs.2.1, h.last, h.base,
    show ((p : ℤ) + i).toNat = p+i by omega, show p+i ≠ 227 by omega, h.source.read i hi, hw, reg, src,
    w F (by omega), w p (by omega), w i (by omega), w x.length (by omega),
    show bits ((p : ℤ) + i) ≤ ((win F).env 0).width by rw [← Nat.cast_add]; exact w _ (by omega),
    show bits ((i : ℤ) + i) ≤ ((win F).env 0).width by rw [← Nat.cast_add]; exact w _ (by omega)]
  omega

theorem prep_writes (m : Memory) : writesIn scratch prepOps m := by
  simp [prepOps, writesIn, Named.Op.lower, Op.writeAddress]

theorem prep_post (h : Front F p x i m) (hi : i ≤ x.length) :
    Prepared F p x i (evalBlock prepOps m) := by
  have fr := evalBlock_frame (prep_writes m)
  have keep := h.toLayout.keep (fun a _ ha => fr a ha)
  have hF := h.high
  have hp := h.low
  refine ⟨⟨⟨keep, ⟨keep.base, ?_, ?_⟩, ?_⟩,
    CVPRelease.Heap.image_of_agree h.image ?_⟩, ?_, ?_, ?_⟩
  · simp [prepOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, h.regs.2.1]
  · simp [prepOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, h.regs.2.2]
  · simp [prepOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, h.last]
  · intro a ha
    exact fr a (by rw [mem_scratch]; omega)
  · simp [prepOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, h.base,
      h.regs.2.1, data, two_mul]
  · simp [prepOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      h.ptr, h.regs.2.1, show ((p : ℤ) + i).toNat = p+i by omega, show p+i ≠ 227 by omega, h.source.read i hi]
  · simp [prepOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      h.last, h.regs.2.1, Nat.cast_sub hi]

theorem prep_runs (h : Front F p x i m) (hi : i ≤ x.length) :
    Runs (win F) prepText m 5 scratch (Prepared F p x i) :=
  Runs.block prepOps (prep_safe h.toCursor hi) (prep_writes m) (prep_post h hi)

/-- The source pointer, effective address, fetched word, doubled index and
both inputs to subtraction are all charged in their pre-step memories. -/
def prepCharge (F p : ℕ) (x : List Bool) (i : ℕ) : ℕ :=
  117 + addressBits p + addressBits (p+i) + bits (loadBits x i) +
    4 * addressBits i + addressBits F + addressBits (2*i) + addressBits x.length

theorem prep_bill (h : Cursor F p x i m) (hi : i ≤ x.length) :
    bill prepOps m = prepCharge F p x i := by
  have hp := h.low
  simp [prepOps, bill, Named.Op.lower, Op.instruction, instructionCost, FasterSVP.RAM.Instr.cost,
    Op.eval, Finsupp.update_apply, h.ptr, h.regs.2.1, h.last, h.base,
    show ((p : ℤ) + i).toNat = p+i by omega, show p+i ≠ 227 by omega, h.source.read i hi]
  rw [← Nat.cast_add (R := ℤ) p i, ← Nat.cast_add (R := ℤ) i i]
  change 25 + addressBits p + addressBits i +
    (17 + addressBits (p+i) + bits (loadBits x i) +
    (25 + addressBits i + addressBits i +
    (25 + addressBits F + addressBits (i+i) +
    (25 + addressBits x.length + addressBits i)))) = _
  rw [prepCharge, two_mul]
  omega

theorem prep_exec (h : Front F p x i s.mem) (hi : i ≤ x.length)
    (live : s.halted = false) (placed : Placed H s.pc prepCode) :
    ∃ t : State, run H 5 s = PMF.pure t ∧ t.halted = false ∧ t.pc = s.pc + 5 ∧
      Prepared F p x i t.mem ∧ SameOutside scratch s.mem t.mem ∧
      WritePrefix H s 5 scratch ∧ t.time = s.time + prepCharge F p x i := by
  rw [← prep_bill h.toCursor hi]
  exact block_exec (prep_safe h.toCursor hi) (prep_runs h hi) live placed

end
end CVPRelease.Install
