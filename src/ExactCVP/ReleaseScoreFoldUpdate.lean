import ExactCVP.ReleaseScoreFoldMemory

/-! # Instruction proofs for the cache, comparison and scalar call -/

namespace CVPRelease.ScoreFold

open LinftySVP.Algorithm (Memory Program State bits run)
open LinftySVP.Algorithm.Structured (At fragment SameOutside testState testState_pc Op
  transfer transfer_mem transfer_pc run_transfer)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log rowView)
open ScoreRAM
open Spec (Basis Coeff)
open CVPBase.Distance (key squared denominator)

open LinftySVP.Algorithm (bits_sub_bound addressBits)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open RSA.Machine.Primitives

variable {m n w p q H L : ℕ} {W : Window} {s u y : Memory}
  {B : Basis m n} {t : Fin m → ℚ} {a c : Reply n} {x z : Row n}

theorem one_fits (room : 256 < W.hi) : bits (1 : ℤ) ≤ (W.env 0).width :=
  address_word (i := 1) (by omega)

theorem copy_exact {r : ℕ} {v : ℤ} (room : 256 < W.hi) (endpoint : r ≤ W.hi)
    (ptr : s 214 = (r : ℤ)) (on : s 215 = 1) (val : s 220 = v)
    (fit : bits v ≤ (W.env 0).width) :
    ∃ y, Traced W (block copyOps) s y 2 updateWrites [none,none] ∧
      y 216 = s 216 ∧ y 217 = (r : ℤ) ∧ y 218 = v := by
  have wr : addressBits r ≤ (W.env 0).width := address_word endpoint
  have one := one_fits room
  have safe : safeBlock W copyOps s := by
    simp [copyOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, ptr, on, val, wr, one, fit]
    omega
  have writes : writesIn updateWrites copyOps s := by
    simp [copyOps, writesIn, lower, Op.writeAddress, mem_updateWrites]
  have path := ExactRun.ofBlock copyOps safe writes
  refine ⟨_, ⟨path, rfl, Observed.ops _ (by simp [copyOps, lower]) rfl⟩,
    ?_, ?_, ?_⟩ <;>
    simp [copyOps, evalBlock, lower, Op.eval, Finsupp.update_apply, ptr, on, val]

theorem mark_exact (room : 256 < W.hi) (s : Memory) :
    ∃ y, Traced W (block markOps) s y 1 updateWrites [none] ∧
      y 216 = 1 ∧ y 217 = s 217 ∧ y 218 = s 218 := by
  have one := one_fits room
  have safe : safeBlock W markOps s := by
    simp [markOps, safeBlock, safeOp, lower, Op.instruction, operands, memoryAddresses, one]
    omega
  have writes : writesIn updateWrites markOps s := by
    simp [markOps, writesIn, lower, Op.writeAddress, mem_updateWrites]
  have path := ExactRun.ofBlock markOps safe writes
  refine ⟨_, ⟨path, rfl, Observed.ops _ (by simp [markOps, lower]) rfl⟩,
    ?_, ?_, ?_⟩ <;>
    simp [markOps, evalBlock, lower, Op.eval, Finsupp.update_apply]

theorem diff_exact (room : 256 < W.hi) (old : bits (s 218) ≤ (W.env 0).width)
    (new : bits (s 220) ≤ (W.env 0).width) :
    Traced W (block diffOps) s (s.update 219 (s 218 - s 220)) 1 updateWrites [none] := by
  have safe : safeBlock W diffOps s := by
    simp [diffOps, safeBlock, safeOp, lower, Op.instruction, operands, memoryAddresses,
      old, new]
    omega
  have writes : writesIn updateWrites diffOps s := by
    simp [diffOps, writesIn, lower, Op.writeAddress, mem_updateWrites]
  exact ⟨ExactRun.ofBlock diffOps safe writes, rfl,
    Observed.ops _ (by simp [diffOps, lower]) rfl⟩

theorem Registers.present (tag : s 216 = 1) (ptr : s 217 = (x.1 : ℤ))
    (val : s 218 = key B t x.2) : Registers B t (some x) s := by
  refine ⟨tag, fun z e => ?_⟩
  cases e
  exact ⟨ptr, val⟩

theorem compare_exact (room : 256 < W.hi) (old : Winner W w B t (some x) s)
    (cand : Candidate W w (some z) s) (val : s 220 = key B t z.2)
    (fit : bits (s 220) ≤ scoreWidth w m n) (wide : scoreWidth w m n + 1 ≤ (W.env 0).width) :
    ∃ y, Traced W compareText s y 4 updateWrites [none,none,none,none] ∧
      Registers B t (advance B t (some x) (some z)) y := by
  obtain ⟨idx, prev⟩ := old.payload x rfl
  obtain ⟨ptr, loc, _⟩ := cand.payload z rfl
  have keyFit : bits (s 218) ≤ scoreWidth w m n := by
    rw [prev]
    exact (old.valid x rfl).2
  have path := diff_exact room (keyFit.trans (Nat.le_of_succ_le wide))
    (fit.trans (Nat.le_of_succ_le wide))
  let u := s.update 219 (s 218 - s 220)
  have diff : u 219 = s 218 - s 220 := by simp [u]
  have bound : bits (u 219) ≤ (W.env 0).width := by
    rw [diff]
    exact (bits_sub_bound _ _ keyFit fit).trans wide
  have lt : 0 < u 219 ↔ Tiny.score B t z.2 < Tiny.score B t x.2 := by
    rw [diff, sub_pos, prev, val]
    exact score_lt_iff ..
  have tag : s 216 = 1 := old.tag
  rw [advance]
  split
  · rename_i better
    have addr : u 214 = (z.1 : ℤ) := by simp [u, Finsupp.update_apply, ptr]
    have on : u 215 = 1 := by simp [u, Finsupp.update_apply, cand.tag, flag]
    have next : u 220 = key B t z.2 := by simp [u, Finsupp.update_apply, val]
    rw [val] at fit
    obtain ⟨y, copy, same, index, stored⟩ := copy_exact room
      ((Nat.le_add_right ..).trans loc.finish) addr on next (fit.trans (Nat.le_of_succ_le wide))
    have branch := trace_yes (r := ⟨219, by decide⟩) (b := .skip) (lt.mpr better) room bound copy
    exact ⟨y, path.seq branch, Registers.present (same.trans (by
      simp [u, Finsupp.update_apply, tag])) index stored⟩
  · rename_i keep
    have branch := trace_no (r := ⟨219, by decide⟩) (a := block copyOps) (mt lt.mp keep)
      room bound (by decide : ctl ∈ updateWrites) (trace_skip ..)
    refine ⟨_, path.seq branch, Registers.present ?_ ?_ ?_⟩ <;>
      simp [u, show ctl = 256 from rfl, Finsupp.update_apply, tag, idx, prev]

/-- Reading the old key only occurs under a positive old flag. -/
theorem commit_exact (room : 256 < W.hi) (old : Winner W w B t a s)
    (cand : Candidate W w (some z) s) (val : s 220 = key B t z.2)
    (fit : bits (s 220) ≤ scoreWidth w m n) (wide : scoreWidth w m n + 1 ≤ (W.env 0).width) :
    ∃ y, Traced W commitText s y (commitTicks a) updateWrites (commitLog a) ∧
      Registers B t (advance B t a (some z)) y := by
  cases a with
  | none =>
    have tag : s 216 = 0 := old.tag
    obtain ⟨ptr, loc, _⟩ := cand.payload z rfl
    rw [val] at fit
    obtain ⟨u, copy, _, index, stored⟩ := copy_exact room ((Nat.le_add_right ..).trans loc.finish)
      ptr cand.tag val (fit.trans (Nat.le_of_succ_le wide))
    obtain ⟨y, mark, marked, idx, keyEq⟩ := mark_exact room u
    have path := trace_no (r := ⟨216, by decide⟩) (a := compareText)
      (by change ¬ 0 < s 216; omega) room
      (by change bits (s 216) ≤ _; rw [tag]; exact Nat.zero_le _) (by decide) (copy.seq mark)
    refine ⟨_, path, Registers.present ?_ ?_ ?_⟩ <;>
      simp [show ctl = 256 from rfl, Finsupp.update_apply, marked, idx, index, keyEq, stored]
  | some x =>
    have tag : s 216 = 1 := old.tag
    obtain ⟨y, path, result⟩ := compare_exact room old cand val fit wide
    exact ⟨y, trace_yes (r := ⟨216, by decide⟩) (b := .seq (block copyOps) (block markOps))
      (by change 0 < s 216; omega) room
      (by change bits (s 216) ≤ _; rw [tag]; exact one_fits room) path, result⟩

/-- Exact instruction count and per-tick indirect log, sharing a single
end memory with the decoded register result. -/
theorem update_exact (h : Inputs W p q w B t s) (old : Winner W w B t a s)
    (cand : Candidate W w c s) (wide : scoreWidth w m n + 1 ≤ (W.env 0).width) :
    ∃ y, Traced W updateText s y (updateTicks m a c) updateWrites (updateLog p q B t a c) ∧
      Winner W w B t (advance B t a c) y := by
  cases c with
  | none =>
    have path := absent_exact h.room cand.tag
    exact ⟨_, path.enlarge (by decide), old.control⟩
  | some z =>
    obtain ⟨lay, input⟩ := h.scalar cand
    obtain ⟨u, call, scored⟩ := score_exact lay input h.hx h.hv (cand.payload z rfl).2.2
      (Nat.le_of_succ_le wide)
    have first := call.enlarge (show scoreWrites ⊆ updateWrites from Finset.subset_union_left)
    have prior := old.keep (first.frame.mono sub_client) (call.frame 216 (by decide))
      (call.frame 217 (by decide)) (call.frame 218 (by decide))
    obtain ⟨y, finish, regs⟩ := commit_exact h.room prior (cand.keep first.frame)
      scored.value scored.bound wide
    have tag : s 215 = 1 := cand.tag
    have path := trace_yes (r := ⟨215, by decide⟩) (b := .skip)
      (by change 0 < s 215; omega) h.room
      (by change bits (s 215) ≤ _; rw [tag]; exact one_fits h.room) (first.seq finish)
    exact ⟨y, path, old.next h cand path.frame regs⟩

#print axioms one_fits
#print axioms copy_exact
#print axioms mark_exact
#print axioms diff_exact
#print axioms Registers.present
#print axioms compare_exact
#print axioms commit_exact
#print axioms update_exact

end CVPRelease.ScoreFold
