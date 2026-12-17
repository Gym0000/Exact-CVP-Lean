import ExactCVP.ReleaseWarmTargetsCharges

/-!
# A per-write polynomial independent of the row count

Use the charged interval between two visits to the outer guard. The three
instructions at the final failed test have their own interval. This covers
loads, stores, control, and the Euclidean algorithm on arbitrary dirty RAM.
The tighter accumulator and field bounds are in `Acc` and `Result`.
-/

namespace CVPRelease.WarmTargets

open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm renaming Program → Host, State → Cpu, run → executeFor,
  addressBits → addrBits, Memory → Mem, bits → wordBits
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec ActualTags

open RSA.RAM.Lib.Build (Trace)
open LinftySVP.Algorithm.Structured (testState transfer transfer_pc transfer_mem)

/-- A uniform bound for all transient writes, including pointer words.
A is the bit length of the maximum of the data limit and host length. -/
def tempBits (n b A : ℕ) := (1 + 3*A + (width n b + A + 3)^2) * (rowTicks n b + 3)

theorem tempBits_eq (n b A : ℕ) :
    tempBits n b A =
      (1 + 3*A + ((n+1)*(b+2)+1 + A + 3)^2) *
        (78 + 16*n + 12*((1+n*(b+2)+1) + ((n+1)*(b+2)+1))) := by
  unfold tempBits rowTicks foldTicks firstTicks secondTicks
  rw [width_eq]
  unfold halfBits accBits
  ring

def LocalWidths (W : Window) (n b : ℕ) (s : Mem) (j : ℕ) : Prop :=
  ∀ (P : Host) (x : Cpu), x.mem = s → x.halted = false → At P x.pc (code x.pc) →
    WriteWidths P x j (W.unit P.length * (rowTicks n b + 3))

variable {W : Window} {s u : Mem} {m n b j l k : ℕ} {d : Bases}
  {B : Basis m n} {t : Fin m → ℚ} {w : Fin n → Bool}

theorem local_done (path : Steps W targets s u 3) : LocalWidths W n b s 3 := by
  intro P x hx live here
  obtain ⟨y, _, _, _, run⟩ := path x hx
  have span := run P live here P.length (Pilot.B.drawPlacement_end here (by decide))
  exact WriteWidths.of_run span.run
    (span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _))

theorem local_more (room : ctl < W.hi) (on : 0 < s 207)
    (word : wordBits (s 207) ≤ (W.env 0).width) (body : Steps W row s u j)
    (hj : j ≤ rowTicks n b) (tail : LocalWidths W n b (u.update ctl 1) l) :
    LocalWidths W n b s (1+j+2+l) := by
  intro P x hx live here
  subst s
  have lim : x.pc + 111 ≤ P.length := Pilot.B.drawPlacement_end here (by decide)
  have placed : At P x.pc (LinftySVP.Algorithm.Structured.fragment ctl
      (.whilePos 207 (lowered row)) x.pc) := here
  obtain ⟨head, _, branch, edge⟩ := placed.whileParts
  let a := testState 207 (x.pc+3) x
  have pc : a.pc = x.pc+3 := by simp [a, LinftySVP.Algorithm.Structured.testState_pc, on]
  have test : Span W P.length P x a 1 :=
    Steps.testSpan live head (by omega) (by change 256 < W.hi at room; omega) word
  obtain ⟨y, mem, ypc, alive, run⟩ := body a rfl
  have pay := run P rfl (pc ▸ branch) P.length (by rw [pc, row_size]; omega)
  let z := transfer ctl x.pc y
  have back : Span W P.length P y z 2 := by
    apply Steps.transferSpan (alive rfl) _ (by omega) room
    rw [ypc, pc]
    exact edge
  have part := (test.join pay).join back
  have timeBound : z.time ≤ x.time + W.unit P.length * (rowTicks n b+3) :=
    part.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
  apply WriteWidths.join part.run (WriteWidths.of_run part.run timeBound)
  have zm : z.mem = u.update ctl 1 := by rw [show z.mem = y.mem.update ctl 1 from rfl, mem]
  have zp : z.pc = x.pc := transfer_pc ..
  exact tail P z zm rfl (zp.symm ▸ here)

/-- The same physical trace supports the row invariant and the uniform
bound on individual writes. No bound is propagated from a previous row. -/
theorem sized_loop (place : Layout W d m n) (wide : width n b ≤ W.width)
    (fields : Widths b B t) (hk : k ≤ m) (h : Progress d b B t w k s) :
    ∃ z j, Trace W (writes d.left d.right m) targets s z j ∧ j ≤ ticks k n b ∧
      Progress d b B t w 0 z ∧ LocalWidths W n b s j := by
  have ctrl : ctl ∈ writes d.left d.right m := by
    simp [mem_writes, mem_scratch, mem_computing, mem_folding, show ctl = 256 from rfl]
  induction k generalizing s with
  | zero =>
    have off : ¬ 0 < s 207 := by rw [h.regs.count]; omega
    have word : wordBits (s 207) ≤ (W.env 0).width := by rw [h.regs.count]; exact Nat.zero_le _
    have path : Trace W (writes d.left d.right m) targets s (s.update ctl 1) 3 :=
      Writer.loop_done (r := ⟨207, by decide⟩) place.room ctrl off word
    exact ⟨_, _, path, by simp [ticks], h.transfer place, local_done path.steps⟩
  | succ k ih =>
    have on : 0 < s 207 := by rw [h.regs.count]; omega
    have word : wordBits (s 207) ≤ (W.env 0).width := by
      rw [h.regs.count]
      exact address_word (hk.trans place.count)
    obtain ⟨u, j, step, cost, next, fr, pre⟩ := next_row place wide fields hk h
    have body : Trace W (writes d.left d.right m) row s u j := ⟨step, fr, pre⟩
    obtain ⟨z, l, path, bound, result, sizes⟩ := ih (by omega) (next.transfer place)
    refine ⟨z, _, Writer.loop_more (r := ⟨207, by decide⟩) place.room ctrl on word body path,
      ?_, result, local_more place.room on word step cost sizes⟩
    rw [ticks, Nat.succ_mul]
    unfold ticks at bound
    omega

/-- The return memory and duration are chosen before the physical placement. -/
theorem targets_trace (place : Layout W d m n) (fields : Widths b B t)
    (args : Regs s d n m) (src : Inputs s d B t w) :
    ∃ u j, Trace (window W.hi n b) (writes d.left d.right m) targets s u j ∧
      j ≤ ticks m n b ∧ Result d b B t w u ∧ LocalWidths (window W.hi n b) n b s j := by
  have init : Progress d b B t w m s := by
    refine ⟨?_, src, fun _ e => False.elim (by omega)⟩
    rw [Nat.sub_self, advance_zero]
    exact args
  obtain ⟨u, j, path, bound, done, sizes⟩ := sized_loop (place.resize b) le_rfl fields le_rfl init
  have all (i : Fin m) := done.done i i.isLt
  exact ⟨u, j, path, bound,
    ⟨done.regs, done.input, fun i => (all i).left, fun i => (all i).right,
      fun i => (all i).leftBits, fun i => (all i).rightBits⟩, sizes⟩

/-- In addition to the exact output and actual charges, every physical
write, even one overwritten before the return, has polynomial bit length. -/
theorem targets_sized {P : Host} {x : Cpu} (place : Layout W d m n) (fields : Widths b B t)
    (args : Regs x.mem d n m) (src : Inputs x.mem d B t w)
    (live : x.halted = false) (here : At P x.pc (code x.pc)) :
    ∃ z j, Placed W.hi b d B t w P x z j ∧
      WriteWidths P x j (tempBits n b (addrBits (max W.hi P.length))) := by
  obtain ⟨u, j, path, bound, out, sizes⟩ := targets_trace place fields args src
  obtain ⟨z, mem, pc, running, run⟩ := path.steps x rfl
  subst u
  exact ⟨z, j, ⟨bound, pc, running live, out, path.frame, path.writes P x rfl live here,
    run P live here P.length (Pilot.B.drawPlacement_end here (by decide))⟩,
    sizes P x rfl live here⟩

#print axioms tempBits_eq
#print axioms sized_loop
#print axioms targets_sized

end CVPRelease.WarmTargets
