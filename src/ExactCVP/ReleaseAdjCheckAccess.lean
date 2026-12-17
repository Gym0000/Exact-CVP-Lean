import ExactCVP.ReleaseAdjCheckCost

/-! # Exact indirect reads, including the suffix after a failed comparison -/

namespace CVPRelease.AdjCheck

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open CacheRAM (diagonals predecessors targets)

variable {n a w k : ℕ} {s : Memory} {C : Cache n} {W : Window}

open Edge (Observed Log loopLog loopLog_length)
open Chunks (blockLog indirect Follows)
open CacheRAM (forward)

def fetchLog (a : ℕ) (C : Cache n) (i : Fin n) : Log :=
  [some (.read (diagonals a n+i.val) (diag C i)),
   some (.read (predecessors a n+i.val) (C.before i)), none, none, none, none]

def rowLog (a : ℕ) (C : Cache n) (i : Fin n) : Log :=
  fetchLog a C i ++ ([none,none,none] ++ List.replicate 5 none)

/-- The countdown is reversed to visit consecutive rows in increasing order.
Each none rules out both an indirect read and an indirect write. -/
def accessLog (a : ℕ) (C : Cache n) : Log :=
  List.replicate 9 none ++ loopLog (fun j => rowLog a C (forward j)) n le_rfl

theorem accessLog_length (a : ℕ) (C : Cache n) : (accessLog a C).length = ticks n := by
  rw [accessLog,List.length_append,loopLog_length (ticks := 14) (fun _ => rfl)]
  rfl

theorem fetch_accesses (high : 257 ≤ a) (h : Input a C s) (j : Fin n)
    (cur : Cursor a C j.val k s) : Observed (block fetchOps) s (fetchLog a C j) := by
  have ne : predecessors a n + j.val ≠ 26 := by unfold predecessors diagonals targets; omega
  apply Observed.ops _ (by simp [fetchOps, Named.Op.lower])
  simp only [fetchLog, fetchOps, blockLog, Named.Op.lower, instruction, eval, indirect,
    bank_address_zero, Finsupp.update_apply, cur.ptrD, cur.ptrB, Int.toNat_natCast, h.cache.diag,
    h.cache.prev, ite_eq_right (show (23 : ℕ) ≠ 26 by decide), ite_eq_right ne, diag]

theorem check_accesses (s : Memory) : Observed checkText s [none,none,none] := by
  intro P z mem live here
  obtain ⟨test, _, jump, arm⟩ := Returning.if_parts here
  rw [bank_address_zero] at test
  let v := testState 28 (z.pc+3) z
  have first : Follows P z [none] := Follows.jump test
  refine first.append (u := v) (r := [none,none]) (test_run live test) ?_
  by_cases on : 0 < s 28
  · have pc : v.pc = z.pc+3 := by simp [v, LinftySVP.Algorithm.Structured.testState_pc, mem, on]
    have yes : Observed (block rejectOps) s [none,none] :=
      Observed.ops _ (by simp [rejectOps, Named.Op.lower]) rfl
    apply yes P v mem rfl
    rw [pc]
    exact arm
  · have pc : v.pc = z.pc+1 := by simp [v, LinftySVP.Algorithm.Structured.testState_pc, mem, on]
    apply Follows.transfer (target := z.pc+3+2) rfl
    rw [pc]
    exact jump

theorem row_accesses (lay : Layout W a n w) (fit : Fits w C) (i : Fin n)
    (h : Tracking a C (i.val+1) s) : Observed body s (rowLog a C (forward i)) := by
  let j := forward i
  have cur : Cursor a C j.val (i.val+1) s := h.cursor
  obtain ⟨x, fetch, _, _, diff⟩ := fetch_row lay fit h.data j cur
  have vX : Verdict C j.val x :=
    h.verdict.keep (fetch.frame 30 (by decide)) (fetch.frame 220 (by decide))
  obtain ⟨y, test, _⟩ := check_exact lay fit j (by dsimp [j,forward]; omega)
    ((fetch.frame 210 (by decide)).trans h.data.count)
    ((fetch.frame 20 (by decide)).trans cur.left) diff vX
  have endRow : Observed (block advanceOps) y (List.replicate 5 none) :=
    Observed.ops _ (by simp [advanceOps, Named.Op.lower]) rfl
  exact (fetch_accesses lay.high h.data j cur).seq fetch rfl ((check_accesses x).seq test rfl endRow)

/-- This observation is about the opcodes fetched by the host at each
supported state, including all control transfers. -/
theorem accesses (high : 257 ≤ a) (h : Input a C s) : Observed text s (accessLog a C) := by
  have lay := layout high n (cacheBits C)
  have fit := cache_fits C
  obtain ⟨x, path, init⟩ := init_exact lay h
  have entry : Observed (block initOps) s (List.replicate 9 none) :=
    Observed.ops _ (by simp [initOps, Named.Op.lower]) rfl
  refine entry.seq path rfl ?_
  exact Observed.countdown (reg := r[20]) (b := body) (ticks := 14)
    (I := Tracking a C) (f := fun i => rowLog a C (forward i)) (fun _ => rfl)
    (fun _ _ g => g.cursor.left) (fun _ _ g => g.control high)
    (fun _ _ hk g => iteration lay fit hk g) (fun i _ g => row_accesses lay fit i g) init

#print axioms accessLog
#print axioms accessLog_length
#print axioms accesses
end CVPRelease.AdjCheck
