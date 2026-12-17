import ExactCVP.ReleaseSignedPrice
import ExactCVP.ReleaseSplit
import ExactCVP.ReleaseEdge
import ExactCVP.ReleaseIncumbentPublic
import ExactCVP.ReleaseIncumbentZero

/-!
# Physical signed-block incumbent

* `text` is the fixed 75-instruction update. Its only input descriptors
  are 130–140, the cache in 141–145 and `BlockABI.Result` in 250–253.
  `execute` supplies the composable run, the per-tick access log and the
  exact placed return with a polynomial bound on the actual clock delta.
* `update_run` and `update_placed` allow a caller-supplied window.
  `abort_placed` uses just the result tag. It never reads either payload.
  `update_accesses` gives all reads from the original rows on success.
* `extractText` returns the final triple in 142–144. A clear 141 identifies
  use of the fallback, even when a genuine candidate could be (0,0,0).
  `lastText` is the consecutive update and extraction, with no intervening
  handoff. `finish` relates that run to all previous replies.
* `execute_schedule` and `scheduled_records` prove agreement for the
  chronological traversal. `Visits` accepts concrete entries at arbitrary
  live sites between calls and totals the ticks and charges of these
  fragments. There is no probability, solver accuracy or call-law premise.
* `Boundary` exercises placed runs at PC 2 with a destructive continuation.
-/

namespace CVPRelease.Incumbent

open CVP.Checks.AVW.Minimum (Coord)
open CVP.Checks.AVW.Vectors (TripleIndex)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)

variable {a b c d T X Y Z w : ℕ} {W : Window} {m u : Memory}
    {J : Split.IntInput a b c d} {g : Split.BlockId a b c T}
    {p : TripleIndex a b c} {q : Option (TripleIndex a b c)} {o : Option (Coord T)}

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {H : Program} {s t : State} {L : ℕ}

/-- Finish an arbitrary prefix with one actual update and immediate
extraction. All occurrences, including coincident clamped replies, remain
in the list on which the original right fold is evaluated. -/
theorem finish (ht : 0 < T) (high : High X Y Z) (xs : List (Reply a b c T))
    (h : Input J X Y Z g (xs.foldl (update (J.search ht)) none) o s.mem)
    (live : s.halted = false) (here : At H s.pc (lastCode s.pc)) :
    let S := J.search ht
    let q := xs.foldl (update S) none
    let all := xs ++ [(g,o)]
    let r := Split.prefer J.cost q (S.candidate g o)
    let W := window a b c d T X Y Z (rowWidth J)
    let k := ticks J ht g q o + extractTicks r
    let A := addrWidth a b c d T X Y Z (s.pc+6)
    Runs W lastText s.mem k writes (fun u => Input J X Y Z g r o u ∧ Extracted J r u) ∧
    ∃ z, Return W (s.pc+81) H s z 81 k writes ∧ PrefixIn lastText s.mem k writes ∧
      SameOutside writes s.mem z.mem ∧ k ≤ 14*d + 51 ∧
      z.time ≤ s.time + unitBound A (rowWidth J) * (14*d+51) ∧
      Input J X Y Z g r o z.mem ∧ Answer J ht all z.mem ∧
      observe a b c z.mem = Split.best J.cost (all.map (liftReply S)) := by
  intro S q all r W k A
  have lay := layout a b c d T (rowWidth J) high
  have fit := row_fit J
  obtain ⟨z,ret,pre,input,out⟩ := last_placed ht lay fit h live here le_rfl
  have next : all.foldl (update S) none = r := by rw [List.foldl_append]; rfl
  have last : Extracted J (all.foldl (update S) none) z.mem := next.symm ▸ out
  have frame := ret.frame _ le_rfl z (by rw [ret.span.run, PMF.mem_support_pure_iff])
  have extra : extractTicks r ≤ 6 := by cases r <;> simp [extractTicks]
  have fuel : k ≤ 14*d+51 := by
    have first := ticks_le J ht g q o
    unfold k
    omega
  have price : W.unit (s.pc+81) ≤ unitBound A (rowWidth J) :=
    (price_le a b c d T X Y Z (rowWidth J) (s.pc+6)).2
  refine ⟨last_run ht lay fit h,z,ret,pre,frame,fuel,
    ret.span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul price fuel) _),
    input,answer ht all last,?_⟩
  rw [last.cache.observe_eq,foldl_update,foldl_best]
  rfl

/-- Reusing the epilogue on a missing result, with a possibly occupied
cache, requires no table, descriptor, or candidate data. -/
theorem abort_keeps (ht : 0 < T) (g : Split.BlockId a b c T)
    (old : Cached J q s.mem) (abort : BlockABI.Result (N := T) s.mem none)
    (live : s.halted = false) (here : At H s.pc (code s.pc)) :
    ∃ z, Return finishWindow (s.pc+75) H s z 75 3 {256} ∧
      z.time = s.time + abortTime s.pc ∧ z.mem = s.mem.update 256 1 ∧
      Cached J (Split.prefer J.cost q ((J.search ht).candidate g none)) z.mem ∧
      observe a b c z.mem = q ∧
      ∀ j < 3, ∀ v ∈ (run H j s).support,
        H[v.pc]?.map (memoryAddresses v.mem) = some [if j = 0 then 250 else 256] := by
  obtain ⟨z,ret,_,eq,clock,trace⟩ := abort_placed (W := finishWindow)
    (by decide) abort live here le_rfl
  have fr := ret.frame _ le_rfl z (by rw [ret.span.run, PMF.mem_support_pure_iff])
  have kept := old.keep (fr.mono (show ({256} : Finset ℕ) ⊆ scratch by decide))
  have same : Split.prefer J.cost q ((J.search ht).candidate g none) = q := prefer_right ..
  rw [same]
  exact ⟨z,ret,clock,eq,kept,kept.observe_eq,fun j hj v hv => (trace j hj v hv).2.2⟩

#print axioms text
#print axioms code
#print axioms extractText
#print axioms extractCode
#print axioms lastText
#print axioms lastCode
#print axioms ticks
#print axioms totalTicks
#print axioms budget
#print axioms rowWidth
#print axioms accessLog
#print axioms prefer_assoc
#print axioms foldl_choose
#print axioms missing_iff
#print axioms update_run
#print axioms update_placed
#print axioms update_accesses
#print axioms abort_keeps
#print axioms execute
#print axioms execute_schedule
#print axioms scheduled_records
#print axioms finish_placed
#print axioms finish
#print axioms Boundary.giant_abort
#print axioms Boundary.giant_fallback
#print axioms Boundary.negative_rows
#print axioms Boundary.strictly_worse
#print axioms Boundary.giant_width
#print axioms no_load_zero
#print axioms Boundary.tie_frame
#print axioms Boundary.zero_dim_schedule

end CVPRelease.Incumbent
