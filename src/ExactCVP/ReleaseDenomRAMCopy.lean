import ExactCVP.ReleaseDenomRAMProtect

/-! # A descending copy that restores the saved control word before each load -/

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

def cell (l k : ℕ) : Finset ℕ := {22,27,28,256,source l+k}

theorem cell_mem {a : ℕ} :
    a ∈ cell l k ↔ a = 22 ∨ a = 27 ∨ a = 28 ∨ a = 256 ∨ a = source l+k := by
  simp only [cell, Finset.mem_insert, Finset.mem_singleton]

theorem cell_subset (i : Fin (2*l)) : cell l i.val ⊆ area l := by
  intro a ha
  rw [cell_mem] at ha
  rw [mem_area, dest]
  omega

theorem Copying.read (h : Copying W f k m) (i : Fin (2*l)) :
    (if 32+i.val = 256 then m 26 else m (32+i.val)) = f i := by
  split
  · exact h.saved i ‹_›
  · exact h.original i ‹_›

theorem Copying.control (h : Copying W f k m) : Copying W f k (m.update ctl 1) := by
  have fr : SameOutside {26,256} m (m.update ctl 1) :=
    (SameOutside.refl _ _).update (by decide) _
  refine ⟨h.regs.keep fr, ?_, ?_, ?_, ?_⟩
  · simpa [show ctl = 256 from rfl, Finsupp.update_apply] using h.narrow
  · intro i hi
    simp [show ctl = 256 from rfl, Finsupp.update_apply, h.saved i hi]
  · intro i hi
    exact (fr _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)).trans
      (h.original i hi)
  · intro i hi
    exact (fr _ (by simp only [Finset.mem_insert, Finset.mem_singleton, source]; omega)).trans
      (h.copied i hi)

theorem Copying.advance (i : Fin (2*l)) (h : Copying W f (i.val+1) m)
    (fr : SameOutside (cell l i.val) m u)
    (count : u 22 = (i.val : ℤ)) (stored : u (source l+i.val) = f i) :
    Copying W f i.val u := by
  have hs : source l = 258 + 2*l := rfl
  have same : u 26 = m 26 := fr _ (by rw [cell_mem]; omega)
  refine ⟨⟨⟨(fr 20 (by rw [cell_mem]; omega)).trans h.regs.one,
    (fr 21 (by rw [cell_mem]; omega)).trans h.regs.length, count,
    (fr 23 (by rw [cell_mem]; omega)).trans h.regs.low⟩,
    (fr 24 (by rw [cell_mem]; omega)).trans h.regs.high,
    (fr 25 (by rw [cell_mem]; omega)).trans h.regs.slot⟩, by rw [same]; exact h.narrow,
    fun j hj => same.trans (h.saved j hj), ?_, ?_⟩
  · intro j hj
    exact (fr _ (by rw [cell_mem]; omega)).trans (h.original j hj)
  · intro j hj
    by_cases eq : j.val = i.val
    · rw [Fin.ext eq]
      exact stored
    · exact (fr _ (by rw [cell_mem]; omega)).trans (h.copied j (by omega))

theorem copy_exact (i : Fin (2*l)) (room : limit l ≤ W.hi)
    (h : Copying W f (i.val+1) m) (wide : bits (f i) ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block copyOps) m u 6 (area l) ∧ Copying W f i.val u := by
  have hs : source l = 258 + 2*l := rfl
  unfold limit dest at room
  have lo : bits (32 : ℤ) ≤ (W.env 0).width := address_word (i := 32) (by omega)
  have hi : bits (m 24) ≤ (W.env 0).width := by rw [h.regs.high]; exact address_word (by omega)
  have slot : bits (256 : ℤ) ≤ (W.env 0).width := address_word (i := 256) (by omega)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wi : addressBits i.val ≤ (W.env 0).width := address_word (i := i.val) (by omega)
  have wc : bits ((i.val : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have src : bits (32+(i.val : ℤ)) ≤ (W.env 0).width := by
    have eq : 32+(i.val : ℤ) = ((32+i.val : ℕ) : ℤ) := by omega
    rw [eq]
    exact address_word (by omega)
  have dst : bits (m 24+(i.val : ℤ)) ≤ (W.env 0).width := by
    rw [h.regs.high, ← Nat.cast_add]
    exact address_word (by omega)
  have ea : (32+(i.val : ℤ)).toNat = 32+i.val := by omega
  have eb : (m 24+(i.val : ℤ)).toNat = source l+i.val := by rw [h.regs.high]; omega
  have ne22 : 32+i.val ≠ 22 := by omega
  have ne27 : 32+i.val ≠ 27 := by omega
  have above : 22 ≠ source l+i.val := by omega
  have safe : safeBlock W copyOps m := by
    simp [copyOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, h.regs.slot, h.regs.count, h.regs.one, h.regs.low,
      ea, eb, ne22, ne27, h.read i, h.narrow, wide, lo, hi, slot, one, wi, wc, src, dst]
    omega
  have wr : writesIn (cell l i.val) copyOps m := by
    simp [copyOps, writesIn, Named.Op.lower, writeAddress, eval, Finsupp.update_apply,
      h.regs.slot, h.regs.count, h.regs.one, cell_mem, eb]
  have path := ExactRun.ofBlock copyOps safe wr
  refine ⟨_, path.enlarge (cell_subset i), h.advance i path.frame ?_ ?_⟩ <;>
    simp [copyOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.regs.slot,
      h.regs.count, h.regs.one, h.regs.low, ea, eb, ne22, ne27, h.read i, above]

theorem copy_loop (room : limit l ≤ W.hi)
    (wide : ∀ i, bits (f i) ≤ (W.env 0).width) (start : Copying W f (2*l) m) :
    ∃ u, ExactRun W (.whilePos ⟨22, by decide⟩ (block copyOps)) m u
      (2*l*(6+3)+3) (area l) ∧ Copying W f 0 u := by
  have bound : 2*l ≤ W.hi := by unfold limit dest source at room; omega
  obtain ⟨u, path, done, _⟩ := ExactRun.countdown (r := 22) (b := block copyOps)
    (I := Copying W f) (ticks := 6) (layout room).room (Finset.mem_union_left _ ctrl) bound
    (fun _ _ inv => inv.regs.count) (fun _ _ inv => inv.control)
    (fun j _ hj inv => copy_exact ⟨j,hj⟩ room inv (wide _)) start
  exact ⟨u, path, done⟩

#print axioms copy_exact
#print axioms copy_loop

end CVPRelease.DenomRAM.Stage
