import ExactCVP.ReleaseReverseRAMText

/-! # Clear exactly the first k cells, including on dirty entry -/

namespace CVPRelease.ReverseRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open ScalarBounds (tapeBound ratBits)
open IntegerReverse (program before tapeBits)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

def initWrites (vec k : ℕ) : Finset ℕ := {20, 21, 22, 23, 256} ∪ rg vec k

theorem init_subset (vec k : ℕ) : initWrites vec k ⊆ writes vec k := by
  apply Finset.union_subset_union _ (Finset.Subset.refl _)
  refine Finset.Subset.trans ?_ (show CenterRAM.scanWrites ⊆ bankWrites from
    CenterRAM.scan_subset.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rw [CenterRAM.mem_scan]
  omega

/-- No condition on words below the advancing frontier. -/
structure Clearing (vec k left : ℕ) (m : Memory) : Prop where
  zero : m 21 = 0
  one : m 22 = 1
  ptr : m 250 = (vec : ℤ)
  count : m 20 = (left : ℤ)
  done : ∀ j : Fin k, left ≤ j.val → m (vec+j.val) = 0

variable {W : Window} {m : Memory} {vec k left : ℕ}

theorem Clearing.transfer (h : Clearing vec k left m) (high : 256 < vec) :
    Clearing vec k left (m.update ctl 1) := by
  have keep := SameOutside.update_singleton m ctl 1
  refine ⟨(keep 21 (by decide)).trans h.zero, (keep 22 (by decide)).trans h.one,
    (keep 250 (by decide)).trans h.ptr, (keep 20 (by decide)).trans h.count, fun j hj => ?_⟩
  exact (keep _ (by rw [Finset.mem_singleton]; change vec+j.val ≠ 256; omega)).trans (h.done j hj)

theorem seed_run (room : 256 < W.hi) (top : k ≤ W.hi)
    (ptr : m 250 = (vec : ℤ)) (count : m 251 = (k : ℤ)) :
    Runs W (block seedOps) m 3 (initWrites vec k) (Clearing vec k k) := by
  refine Runs.block seedOps ?_ ?_ ⟨?_, ?_, ?_, ?_, fun j hj => False.elim (j.isLt.not_ge hj)⟩
  · have word : addressBits k ≤ (W.env 0).width := address_word top
    have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
    simp [seedOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, count, word]
    omega
  · simp [seedOps, initWrites, writesIn, Named.Op.lower, writeAddress]
  all_goals simp [seedOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, count, ptr]

theorem zero_step (high : 256 < vec) (top : vec+k ≤ W.hi) (i : Fin k)
    (h : Clearing vec k (i.val+1) m) :
    Runs W (block zeroOps) m 3 (initWrites vec k) (Clearing vec k i.val) := by
  have room : 256 < W.hi := by omega
  have sep : ∀ {a : ℕ}, a ≤ 256 → a ≠ vec+i.val := by intros; omega
  have cast : ((vec : ℤ) + i.val).toNat = vec+i.val := by rw [← Nat.cast_add, Int.toNat_natCast]
  refine Runs.block zeroOps ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_⟩
  · have base := address_word (w := W) (show vec ≤ W.hi by omega)
    have cnt := address_word (w := W) (show i.val+1 ≤ W.hi by omega)
    have idx := address_word (w := W) (show i.val ≤ W.hi by omega)
    have dst := address_word (w := W) (show vec+i.val ≤ W.hi by omega)
    have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
    simp at base cnt idx dst
    simp [zeroOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, h.count, h.zero, h.one, h.ptr, cast]
    omega
  · simp [zeroOps, initWrites, writesIn, Named.Op.lower, writeAddress, eval, Finsupp.update_apply,
      h.count, h.one, h.ptr, cast, i.isLt]
  · simp (disch := decide) [zeroOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      h.zero, h.count, h.one, h.ptr, cast, sep]
  · simp (disch := decide) [zeroOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      h.count, h.one, h.ptr, cast, sep]
  · simp (disch := decide) [zeroOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      h.count, h.one, h.ptr, cast, sep]
  · simp (disch := decide) [zeroOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      h.count, h.one, h.ptr, cast, sep]
  · intro j hj
    have ne : vec+j.val ≠ 20 := by omega
    have ne' : vec+j.val ≠ 23 := by omega
    rcases eq_or_lt_of_le hj with eq | lt
    · obtain rfl := Fin.ext eq
      simp [zeroOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
        h.count, h.one, h.zero, h.ptr, cast]
    · simp [zeroOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
        h.count, h.one, h.ptr, cast, ne, ne', lt.ne', h.done j lt]

/-- The independent prologue reads only the cut and vector base from
the caller. Its writes exclude the input registers and the old suffix. -/
theorem prologue_run (high : 256 < vec) (top : vec+k ≤ W.hi)
    (ptr : m 250 = (vec : ℤ)) (count : m 251 = (k : ℤ)) :
    Runs W prologue m (prologueTicks k) (initWrites vec k)
      (fun u => ∀ j : Fin k, u (vec+j.val) = 0) := by
  have room : 256 < W.hi := by omega
  have lim : k ≤ W.hi := by omega
  apply (seed_run room lim ptr count).seq_same
  intro u _ init
  have runZero := Runs.countdown (r := r[20]) (body := block zeroOps) (ticks := 3)
    (I := Clearing vec k) (E := initWrites vec k) room (Finset.mem_union_left _ (by decide))
    lim init (fun _ _ c => c.count) (fun _ _ c => c.transfer high)
    (fun j _ hj c => zero_step high top ⟨j, hj⟩ c)
  exact runZero.result fun _ _ h j => h.done j (Nat.zero_le _)

#print axioms prologue
#print axioms prologue_run

end CVPRelease.ReverseRAM
