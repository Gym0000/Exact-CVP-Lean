import ExactCVP.ReleaseLinkRateCopy
import ExactCVP.ReleaseLinkRateRun

/-!
# Copying a tagged input and its journal

A single back edge repeats the fixed text once per cell including the
header. The copy loop uses the caller's one in register 222 and its
ordinary counter in 226. All cells in the source remain caller-owned.
-/

namespace CVPRelease.LinkRate

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main (lowered ctl)
open RSA.RAM.Lib.Compose Guest

variable {H : Program} {s : State} {B src j k pc : ℕ} {m : Memory} {x : List Bool}

def copyCode (pc : ℕ) : Program :=
  fragment ctl (lowered copyText) pc ++ [.jmpPos 226 pc]

theorem copyCode_length (pc : ℕ) : (copyCode pc).length = 12 := by
  rw [copyCode, copy_fragment]
  rfl

def copyWrites (B len : ℕ) : Finset ℕ :=
  (Finset.range (len+1)).biUnion fun j => Address.completeWrites B j j

/-- A source interval in the caller's frame with the actual tagged words. -/
def Source (B src : ℕ) (x : List Bool) (m : Memory) : Prop :=
  ∀ i ≤ x.length, src+i < B ∧ (src+i < 220 ∨ 240 ≤ src+i) ∧ m (src+i) = loadBits x i

theorem copy_frame {u : Memory} {len : ℕ} (fr : SameOutside (copyWrites B len) m u) :
    Frame B m u := by
  intro a low own
  apply fr
  intro hit
  obtain ⟨i,_,ha⟩ := Finset.mem_biUnion.mp hit
  simp only [Address.completeWrites, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, data, slot] at ha
  omega

/-- The already copied prefix and untouched tail are specified. The data
and journal slots still to be overwritten may contain arbitrary old words. -/
structure CopyInv (B src : ℕ) (x : List Bool) (j k : ℕ) (m : Memory) : Prop where
  high : 257 ≤ B
  size : j + k = x.length + 1
  regs : Regs B j m
  base : m 227 = (src : ℤ)
  count : m 226 = (k : ℤ)
  source : Source B src x m
  values : ∀ i < j, m (data B i) = loadBits x i
  journal : ∀ i < j, m (slot B i) = data B i
  tail : Clean (B + 2*(x.length+1)) m

theorem CopyInv.entry_image (h : CopyInv B src x (x.length+1) 0 m) :
    Image B (loadBits x) (List.range (x.length+1)) m := by
  constructor
  · intro i
    by_cases hi : i < x.length+1
    · exact h.values i hi
    · rw [h.tail _ (by unfold data; omega)]
      exact (Finsupp.notMem_support_iff.mp fun hm =>
        hi (Finset.mem_range.mp (loadBits_support_subset x hm))).symm
  · intro i
    by_cases hi : i < x.length+1
    · rw [h.journal i hi, List.getElem?_eq_getElem (by rwa [List.length_range]),
        List.getElem_range]
      rfl
    · rw [h.tail _ (by unfold slot; omega), List.getElem?_eq_none
        (by rw [List.length_range]; omega)]
      rfl
  · intro i hi
    exact List.mem_range.mpr (Finset.mem_range.mp
      (loadBits_support_subset x (Finsupp.mem_support_iff.mpr hi)))

theorem CopyInv.args (h : CopyInv B src x j (k+1) m) :
    CopyArgs B src j k (loadBits x j) m := by
  obtain ⟨_,own,word⟩ := h.source j (by have := h.size; omega)
  exact ⟨h.high,h.regs,h.base,h.count,by omega,word⟩

theorem CopyInv.next (h : CopyInv B src x j (k+1) m) :
    CopyInv B src x (j+1) k (copied B src j k (loadBits x j) m) := by
  let v := loadBits x j
  have high := h.high
  have above (a : ℕ) (ha : B ≤ a) :
      copied B src j k v m a =
        if a = slot B j then (data B j : ℤ) else if a = data B j then v else m a := by
    simp [copied, Address.writerMem, appendWrite, prepared, Finsupp.update_apply,
      show a ≠ 221 by omega, show a ≠ 223 by omega, show a ≠ 224 by omega,
      show a ≠ 225 by omega, show a ≠ 226 by omega]
  have keep (a : ℕ) (lo : a < B) (own : a < 220 ∨ 226 < a) :
      copied B src j k v m a = m a := by
    simp [copied, Address.writerMem, appendWrite, prepared, Finsupp.update_apply,
      show a ≠ 221 by omega, show a ≠ 223 by omega, show a ≠ 224 by omega,
      show a ≠ 225 by omega, show a ≠ 226 by omega,
      show a ≠ data B j by unfold data; omega, show a ≠ slot B j by unfold slot; omega]
  refine ⟨high, by have := h.size; omega, ?_, (keep 227 (by omega) (by omega)).trans h.base,
    ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [copied, List.length_append, List.length_range, List.length_singleton] using
      Address.writer_regs high (prepared_regs h.args) j v
  · simp [copied, Address.writerMem, appendWrite, prepared, Finsupp.update_apply,
      show 226 ≠ data B j by unfold data; omega, show 226 ≠ slot B j by unfold slot; omega]
  · intro i hi
    obtain ⟨low, own, read⟩ := h.source i hi
    exact ⟨low,own,(keep _ low (by omega)).trans read⟩
  · intro i hi
    rw [above _ (Heap.le_data ..), ite_eq_right (data_slot_ne B i j)]
    simp only [Heap.data_eq_data]
    split
    · next eq => subst i; rfl
    · exact h.values i (by omega)
  · intro i hi
    rw [above _ (Heap.le_slot ..), ite_eq_right (Heap.slot_data_ne B i j)]
    simp only [Heap.slot_eq_slot]
    split
    · next eq => subst i; rfl
    · exact h.journal i (by omega)
  · intro a ha
    have := h.size
    rw [above _ (by omega), ite_eq_right (show a ≠ slot B j by unfold slot; omega),
      ite_eq_right (show a ≠ data B j by unfold data; omega)]
    exact h.tail a ha

/-- Each round is followed by a real branch, including the last one. -/
def roundFee (B src pc j k : ℕ) (v : ℤ) : ℕ :=
  copyCost B src j k v + (9 + addressBits pc + addressBits k)

theorem copy_round (h : CopyInv B src x j (k+1) s.mem)
    (live : s.halted = false) (start : s.pc = pc) (pl : Placed H pc (copyCode pc)) :
    ∃ t, Clear.Path H s t 12 (roundFee B src pc j k (loadBits x j)) (copyWrites B x.length) ∧
      t.pc = (if k = 0 then pc + 12 else pc) ∧ CopyInv B src x (j+1) k t.mem := by
  have atBody : Placed H s.pc (fragment ctl (lowered copyText) s.pc) := by
    rw [start]
    exact Compile.placed_left pl
  obtain ⟨u, exec, mem, _, _⟩ := copy_placed h.args live atBody
  have next : CopyInv B src x (j+1) k u.mem := mem.symm ▸ h.next
  have upc : u.pc = pc+11 := by rw [exec.pc, start]
  have fetch : H[u.pc]? = some (.jmpPos 226 pc) := by
    rw [upc]
    exact pl 11 (by rw [copyCode_length]; decide)
  have part : Clear.Path H s u 11 (copyCost B src j k (loadBits x j)) (copyWrites B x.length) :=
    ⟨exec.path,exec.live,exec.time,writePrefix_mono exec.writes fun _ ha =>
      Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (by have := h.size; omega),ha⟩⟩
  have jump : Clear.Path H u (testState 226 pc u) 1
      (9 + addressBits pc + addressBits k) (copyWrites B x.length) :=
    Clear.Path.jump exec.live fetch next.count
  refine ⟨_, part.join jump, ?_, next⟩
  rw [testState_pc, next.count, upc]
  split_ifs <;> omega

/-- Sum of the individual instruction prices with the actual down-counter. -/
def copyBill (B src pc : ℕ) (word : ℕ → ℤ) (j count : ℕ) : ℕ :=
  ∑ i ∈ Finset.range count, roundFee B src pc (j+i) (count-1-i) (word (j+i))

theorem copyBill_succ (B src pc : ℕ) (word : ℕ → ℤ) (j k : ℕ) :
    copyBill B src pc word j (k+1) =
      roundFee B src pc j k (word j) + copyBill B src pc word (j+1) k := by
  rw [copyBill, Finset.sum_range_succ', Nat.add_comm, copyBill]
  simp only [Nat.add_zero, Nat.sub_zero, Nat.add_sub_cancel]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [show j + (i+1) = j+1+i by omega, show k - (i+1) = k-1-i by omega]

theorem copy_loop (h : CopyInv B src x j (k+1) s.mem) (live : s.halted = false)
    (start : s.pc = pc) (pl : Placed H pc (copyCode pc)) :
    ∃ t, Clear.Path H s t (12*(k+1)) (copyBill B src pc (loadBits x) j (k+1))
        (copyWrites B x.length) ∧
      t.pc = pc+12 ∧ CopyInv B src x (x.length+1) 0 t.mem := by
  induction k generalizing j s with
  | zero =>
    obtain ⟨t, path, pt, next⟩ := copy_round h live start pl
    rw [copyBill_succ, show copyBill B src pc (loadBits x) (j+1) 0 = 0 by simp [copyBill],
      Nat.add_zero]
    rw [show j+1 = x.length+1 from h.size] at next
    exact ⟨t,path,pt,next⟩
  | succ k ih =>
    obtain ⟨u, path, pt, next⟩ := copy_round h live start pl
    obtain ⟨t, tail, stop, done⟩ := ih next path.live (by simpa using pt)
    rw [copyBill_succ, Nat.mul_succ, Nat.add_comm (12 * (k+1))]
    exact ⟨t,path.join tail,stop,done⟩

theorem run_well {u : State} {l : ℕ} (hw : WellFormed s) (hu : u ∈ (run H l s).support) :
    WellFormed u := by
  induction l generalizing s with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hu
    exact hw
  | succ l ih =>
    obtain ⟨t, ht, endAt⟩ := (PMF.mem_support_bind_iff ..).mp hu
    exact ih (step_wellFormed H s t hw ht) endAt

/-- The copy returns directly at the compiled guest entry. Only the
untouched tail must already satisfy the zero condition of the ABI. -/
theorem run_copy (init : CopyInv B src x 0 (x.length+1) s.mem)
    (well : WellFormed s) (live : s.halted = false) (start : s.pc = pc)
    (pl : Placed H pc (copyCode pc)) :
    ∃ t, Clear.Path H s t (12*(x.length+1)) (copyBill B src pc (loadBits x) 0 (x.length+1))
        (copyWrites B x.length) ∧
      SameOutside (copyWrites B x.length) s.mem t.mem ∧ Frame B s.mem t.mem ∧
      Invoke.Entry B (pc+12) t x (List.range (x.length+1)) := by
  obtain ⟨t,path,stop,done⟩ := copy_loop init live start pl
  have ht : t ∈ (run H (12*(x.length+1)) s).support := by
    rw [path.run_eq, PMF.mem_support_pure_iff]
  refine ⟨t,path,path.frame,copy_frame path.frame,done.high,path.live,stop,run_well well ht,
    ?_,?_⟩
  · rw [List.length_range]
    exact done.regs
  · exact done.entry_image

end CVPRelease.LinkRate
