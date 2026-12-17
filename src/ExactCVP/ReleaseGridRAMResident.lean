import ExactCVP.ReleaseGridRAMInterface

/-! # A single-pointer entry for the original dimension-prefixed array

Register 209 points to the two dimensions in high memory. The output
starts at the exclusive end of the basis fields, computed by this text.
This variant requires no descriptor registers besides the base pointer.
-/

namespace CVPRelease.GridRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open Edge (ExactRun Observed Log)
open Grid (entryBits)

variable {W : Window} {P : Program} {x y z v : State} {s u : Memory}
  {m n g p d l k j : ℕ} {A : Basis m n} {log : Log}

open Chunks (Access blockLog indirect)

def dest (m n p : ℕ) := p+2+2*(m*n)

def descriptorOps : Ops :=
  [.load r[210] r[209], .const r[37] 1, .add r[211] r[209] r[37],
   .load r[213] r[211], .add r[211] r[211] r[37],
   .mul r[212] r[210] r[213], .add r[212] r[212] r[212], .add r[212] r[211] r[212]]

def descriptorWrites : Finset ℕ := {37,210,211,212,213}

def residentText : Text := .seq (block descriptorOps) text
def residentCode (pc : ℕ) := image residentText pc
def residentWrites (m n g p : ℕ) := descriptorWrites ∪ writes (dest m n p) (count m n g)
def residentWindow (m n g p : ℕ) := window m n g (p+2) (dest m n p)

theorem resident_size : (lowered residentText).size = 104 := rfl
theorem resident_clean : RSA.Machine.Primitives.coinFree (lowered residentText) = true := rfl

theorem Regular.shift_from {t : Text} (reg : Regular t) (a b : ℕ) :
    image t (a+b) = (image t b).map (moveJump a) := by
  rw [reg.shift (a+b), reg.shift b, List.map_map]
  apply List.map_congr_left
  intro i _
  cases i <;> simp [moveJump, Nat.add_assoc]

theorem Regular.seq {t v : Text} (left : Regular t) (right : Regular v) : Regular (.seq t v) := by
  have append (a : ℕ) : image (.seq t v) a = image t a ++ image v (a+(lowered t).size) :=
    LinftySVP.Algorithm.Structured.fragment_seq ..
  constructor
  · intro a
    rw [append, append, Nat.zero_add, List.map_append, left.shift a, right.shift_from a]
  · rw [append, List.all_append, left.plain, right.shift (0+(lowered t).size), Bool.true_and]
    apply List.all_eq_true.mpr
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have := List.all_eq_true.mp right.plain j hj
    cases j <;> assumption

theorem resident_regular : Regular residentText :=
  Regular.seq (t := block descriptorOps) ⟨fun _ => rfl, rfl⟩ regular

theorem descriptor_traffic (src : 257 < p) (top : dest m n p ≤ W.hi)
    (fit : m+n ≤ (W.env 0).width) (base : s 209 = (p : ℤ))
    (rows : s p = (m : ℤ)) (cols : s (p+1) = (n : ℤ)) :
    Traffic W (block descriptorOps) s 8 descriptorWrites (Args m n (p+2) (dest m n p))
      [.read p m, .read (p+1) n] := by
  unfold dest at top
  have wo : bits (1:ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wa : bits ((p:ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have wb : bits ((p:ℤ)+1+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ, ← Int.natCast_succ]
    exact address_word (by omega)
  have wm : addressBits m ≤ (W.env 0).width := (Setup.size_self m).trans (by omega)
  have wn : addressBits n ≤ (W.env 0).width := (Setup.size_self n).trans (by omega)
  have wc : bits ((m:ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have wd : bits ((m:ℤ)*n+m*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add]
    exact address_word (by omega)
  have eff : ((p:ℤ)+1).toNat = p+1 := by omega
  have ne₁ : p+1 ≠ 210 := by omega
  have ne₂ : p+1 ≠ 37 := by omega
  have ne₃ : p+1 ≠ 211 := by omega
  have safe : safeBlock W descriptorOps s := by
    simp [descriptorOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, base, rows, cols, eff, ne₁, ne₂, ne₃,
      wo, wp, wa, wb, wm, wn, wc, wd]
    omega
  have wr : writesIn descriptorWrites descriptorOps s := by
    simp [descriptorOps, writesIn, Named.Op.lower, writeAddress, descriptorWrites]
  refine ⟨_, [some (.read p m),none,none,some (.read (p+1) n),none,none,none,none],
    ExactRun.ofBlock descriptorOps safe wr, le_rfl, ?_, ?_, rfl⟩
  · constructor <;> simp [descriptorOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      base, rows, cols, eff, ne₁, ne₂, ne₃, dest, two_mul] <;> omega
  · apply Observed.ops _ (by simp [descriptorOps, Named.Op.lower])
    simp [descriptorOps, blockLog, Named.Op.lower, instruction, eval, indirect,
      Finsupp.update_apply, base, rows, cols, eff, ne₁, ne₂, ne₃]

theorem basis_words :
    WordsAt s p (Spec.basisFields A) ↔
      s p = (m : ℤ) ∧ s (p+1) = (n : ℤ) ∧ WordsAt s (p+2) (fields A) := by
  change WordsAt s p ((m : ℤ) :: (n : ℤ) :: fields A) ↔ _
  rw [wordsAt_cons, wordsAt_cons]

theorem resident_keep (src : 257 < p) (data : WordsAt s p (Spec.basisFields A))
    (fr : SameOutside (residentWrites m n g p) s u) : WordsAt u p (Spec.basisFields A) := by
  apply wordsAt_frame data fr
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have len : (Spec.basisFields A).length = 2+2*(m*n) := by
    change (fields A).length+1+1 = _
    rw [fields_length]
    omega
  rw [len, mem_rg] at hb
  simp only [residentWrites, descriptorWrites, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, mem_writes, dest] at ha
  omega

def residentSchedule (A : Basis m n) (p : ℕ) : List Access :=
  [.read p m, .read (p+1) n] ++ schedule (p+2) (dest m n p) A

theorem resident_traffic (src : 257 < p) (base : s 209 = (p : ℤ))
    (data : WordsAt s p (Spec.basisFields A)) :
    Traffic (residentWindow m n (entryBits A) p) residentText s (8+ticks m n (entryBits A))
      (residentWrites m n (entryBits A) p)
      (fun u => Result A (p+2) (dest m n p) u ∧ WordsAt u p (Spec.basisFields A) ∧ u 209 = (p:ℤ))
      (residentSchedule A p) := by
  let B := residentWindow m n (entryBits A) p
  have lay : Layout B m n (entryBits A) (p+2) (dest m n p) :=
    layout (by omega) (by unfold dest; omega) (apart_disjoint (.inl le_rfl))
  obtain ⟨rows, cols, words⟩ := basis_words.mp data
  have size : m+n ≤ (B.env 0).width := by
    have h := lay.fit
    unfold wordBound at h
    simp only [Window.env]
    omega
  have path := (descriptor_traffic src (W := B) lay.srcEnd size base rows cols).seq
    fun _ fr args => kernel_traffic lay args (wordsAt_frame words fr (by
      apply Finset.disjoint_left.mpr
      intro a h k
      simp only [descriptorWrites, Finset.mem_insert, Finset.mem_singleton] at h
      rw [mem_rg] at k
      omega))
  apply path.mono (Finset.Subset.refl _) le_rfl
  intro u fr h
  refine ⟨h, resident_keep src data fr, (fr 209 ?_).trans base⟩
  simp only [Finset.mem_union, descriptorWrites, Finset.mem_insert, Finset.mem_singleton,
    mem_writes, dest]
  omega

theorem resident_run (src : 257 < p) (base : s 209 = (p : ℤ))
    (data : WordsAt s p (Spec.basisFields A)) :
    Runs (residentWindow m n (entryBits A) p) residentText s (8+ticks m n (entryBits A))
      (residentWrites m n (entryBits A) p)
      (fun u => Result A (p+2) (dest m n p) u ∧ WordsAt u p (Spec.basisFields A) ∧ u 209 = (p:ℤ)) := by
  obtain ⟨_, _, path, bound, out, _⟩ := resident_traffic src base data
  exact ⟨_, _, path.steps, bound, out, path.frame, path.writes⟩

#print axioms residentText
#print axioms residentCode
#print axioms resident_run

end CVPRelease.GridRAM
