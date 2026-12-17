import ExactCVP.ReleaseMatVecDecode

/-! # Finishing a plan, including the absent-reply path -/

namespace CVPRelease.MatVec

open LinftySVP.Algorithm (bits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge
open scoped Matrix
open GDD.External.SD16
open NetTape (Call Plan)

open Chunks (indirect)

variable {W : Window} {s : Memory} {p q r m n w : ℕ} {a : ℤ}
  {plan : Plan m n} {reply : Option (Vec n)}

theorem guard_skipped (W : Window) (off : s 29 = 0) :
    Observed (.whilePos 29 decoderBody) s [none, none, none] := by
  let I := fun (_ : ℕ) (t : Memory) => t 29 = 0
  apply Observed.countdown (W := W) (reg := 29)
    (n := 0) (I := fun j t => j = 0 ∧ I j t) (f := fun _ => []) (ticks := 0)
    (E := controlWrites) (fun _ => rfl)
  · rintro _ t ⟨rfl, ht⟩
    exact ht
  · rintro _ t ⟨rfl, ht⟩
    exact ⟨rfl, by simpa [I, Finsupp.update_apply, show ctl = 256 from rfl] using ht⟩
  · intro j _ hj
    omega
  · intro i
    exact Fin.elim0 i
  · exact ⟨rfl, off⟩

/-- With a clear flag even the multiplier can be stale in the full decoder.
The second phase contributes one direct instruction and three exit ticks. -/
theorem decode_reject_exact (lay : Layout W p q r n n) (args : Args p q r n n a false s) :
    ∃ u, ExactRun W decodeText s u (ticks n 0 + 4) (writes r n) ∧ RowAt u r (0 : Vec n) ∧
      Observed decodeText s (schedule p q r 1 (0 : Mat n 0) 0 ++ [none, none, none, none]) := by
  have small : bits (factor false a) ≤ 0+1 := by
    change bits (1 : ℤ) ≤ 1
    decide
  obtain ⟨t, first, row, log⟩ := reject_exact lay args small (Nat.zero_le _)
  have flag := ((lay.preserved first.frame).1 216 (by decide) (by decide)).trans args.flag
  obtain ⟨v, guard, test⟩ := guard_exact lay.room flag
  have off : v 29 = 0 := test
  have wide : bits (v 29) ≤ (W.env 0).width := by rw [off]; exact Nat.zero_le _
  have no : ¬0 < v 29 := by omega
  have exit := stopped (r := 29) (t := decoderBody) lay.room
    (show ctl ∈ controlWrites by decide) no wide
  have path := guard.seq exit
  have sub : controlWrites ⊆ writes r n :=
    (show controlWrites ⊆ loopWrites r n from Finset.subset_union_left).trans (loop_sub r n)
  have start : Observed (block guardOps) t [none] :=
    Observed.ops _ (by simp [guardOps, Named.Op.lower]) rfl
  exact ⟨_, first.seq (path.enlarge sub), keep_row lay.outputHigh row path.frame,
    log.seq first (schedule_length ..) (start.seq guard rfl (guard_skipped W off))⟩

theorem decode_reject_no_load (lay : Layout W p q r n n) (args : Args p q r n n a false s)
    (P : Program) (t : State) (hm : t.mem = s) (live : t.halted = false)
    (code : At P t.pc (decodeProgram t.pc)) :
    ∀ k < ticks n 0 + 4, ∀ v ∈ (run P k t).support, ZeroStore r n (indirect v.mem P[v.pc]?) := by
  obtain ⟨_, _, _, log⟩ := decode_reject_exact lay args
  let l : Log := schedule p q r 1 (0 : Mat n 0) 0 ++ [none, none, none, none]
  have ok : ∀ e ∈ l, ZeroStore r n e := by
    rw [List.forall_mem_append]
    exact ⟨empty_accesses p q r n 1, by simp [ZeroStore]⟩
  intro k hk v hv
  have len : k < l.length := by
    rw [show l.length = ticks n 0 + 4 by unfold l; rw [List.length_append, schedule_length]; rfl]
    exact hk
  rw [log P t hm live code k len v hv]
  exact ok _ (List.getElem_mem len)

/-- Only an issued call with a present reply uses the resident payloads.
The flag is zero for padding, local rejection and missing service replies. -/
def FinishInput (p q r w : ℕ) (plan : Plan m n) (reply : Option (Vec n)) (s : Memory) : Prop :=
  match plan, reply with
  | .ask c, some x => Args p q r n n c.multiplier true s ∧ Inputs p q w c.change x s ∧
      bits c.multiplier ≤ w
  | _, _ => ∃ a, Args p q r n n a false s

theorem failure_path (lay : Layout W p q r n n) (args : ∃ a, Args p q r n n a false s) (w : ℕ) :
    ∃ u k, ExactRun W decodeText s u k (writes r n) ∧ k ≤ decodeTicks n w ∧
      RowAt u r (0 : Vec n) ∧ Fits (outWidth w n) (0 : Vec n) := by
  obtain ⟨a, h⟩ := args
  obtain ⟨u, path, result, _⟩ := decode_reject_exact lay h
  refine ⟨u, _, path, ?_, result, fun _ => Nat.zero_le _⟩
  rw [decode_rate, (rate n 0).1]
  omega

theorem finish_path (lay : Layout W p q r n n) (input : FinishInput p q r w plan reply s)
    (hw : 3*w ≤ W.width) :
    ∃ u k, ExactRun W decodeText s u k (writes r n) ∧ k ≤ decodeTicks n w ∧
      RowAt u r (plan.finish reply) ∧ Fits (outWidth w n) (plan.finish reply) := by
  cases plan with
  | padding => exact failure_path lay input w
  | rejected => exact failure_path lay input w
  | ask c =>
    cases reply with
    | none => exact failure_path lay input w
    | some x =>
      obtain ⟨args, data, width⟩ := input
      exact decode_path (c := c) (x := x) lay args data width hw

theorem finish_run (lay : Layout W p q r n n) (input : FinishInput p q r w plan reply s)
    (hw : 3*w ≤ W.width) :
    Runs W decodeText s (decodeTicks n w) (writes r n)
      (fun u => RowAt u r (plan.finish reply) ∧ Fits (outWidth w n) (plan.finish reply)) := by
  obtain ⟨u, k, path, cost, row, bound⟩ := finish_path lay input hw
  exact ⟨u, k, path.steps, cost, ⟨row, bound⟩, path.frame, path.writes⟩

#print axioms decode_reject_no_load
#print axioms finish_run

end CVPRelease.MatVec
