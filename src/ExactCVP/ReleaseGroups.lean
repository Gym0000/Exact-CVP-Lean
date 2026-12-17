import ExactCVP.ReleaseRadix
import ExactCVP.ReleaseGroupsCases

/-!
# Stable run descriptors in RAM

Use `groupIDs_run` on the ordered stream pointed to by register 201, `afterSort_run`
on a `Radix.SortedIDs` certificate, or `sortAndGroup_run` to do both stages.
The corresponding `_tight` theorems restrict even transient writes to the
occupied triples and the specified registers (plus the ID array during sort).

Register 200 points to the key table, 202 holds the row count `u` and 207 holds
the base `out` of a region of `3*u` words. Register 22 returns the descriptor
count `g`. Each triple begins at `out + 3*i` and contains the key, zero-based
start and positive length. The scan leaves every ID at its sorted offset.

The scan takes at most `29*u + 6*g + 9` instructions. `groupIDs_exact` and
`afterSort_exact` record the precise frame, including the shorter startup
path on empty input. Together with that frame, `Result.memory_unique` determines
the entire final memory. The placement theorems expose the charged execution.

`Partition.slot` identifies the unique descriptor covering each offset.
`Partition.exact_key` characterizes its entire interval by key equality.
`Partition.reassemble` recovers the sorted stream by concatenation and
`SortedGroups.slice` exposes each original stable filter as a physical buffer.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Groups

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {w : Window} {u src dst out : ℕ} {f : Fin u → ℕ} {ys xs : List (Fin u)}
variable {b L : ℕ} {P : Program} {s : State}

/-- A placed, live returning path. The same step count witnesses the actual
run, price bound, address and operand bounds, and all intermediate writes. -/
structure Returned (w : Window) (L : ℕ) (P : Program) (s : State) (t : Text)
    (budget : ℕ) (E : Finset ℕ) (post : Memory → Prop) (z : State) (steps : ℕ) : Prop where
  pc : z.pc = s.pc + (lowered t).size
  live : z.halted = false
  span : Span w L P s z steps
  bound : steps ≤ budget
  time : z.time ≤ s.time + w.unit L * budget
  value : post z.mem
  frame : SameOutside E s.mem z.mem
  prefixIn : PrefixIn t s.mem steps E
  writes : WritePrefix P s steps E

theorem placed {t : Text} {budget : ℕ} {E : Finset ℕ} {post : Memory → Prop}
    (r : Runs w t s.mem budget E post) (live : s.halted = false)
    (atPC : At P s.pc (fragment ctl (lowered t) s.pc)) (limit : s.pc+(lowered t).size ≤ L) :
    ∃ z steps, Returned w L P s t budget E post z steps := by
  obtain ⟨v,k,path,le,result,fr,pre⟩ := r
  obtain ⟨z,mem,pc,running,all⟩ := path s rfl
  have span := all P live atPC L limit
  exact ⟨z, k, pc, running live, span, le,
    span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _),
    mem.symm ▸ result, by rw [mem]; exact fr, pre, pre P s rfl live atPC⟩

/-- No alignment or initial program-counter restriction is needed. -/
theorem groupIDs_placed (lay : Layout w src dst out f) (len : ys.length = u)
    (ordered : ys.Pairwise (fun i j => f i ≤ f j)) (input : Input s.mem src dst out f ys)
    (live : s.halted = false) (atPC : At P s.pc (fragment ctl (lowered groupIDs) s.pc))
    (limit : s.pc+(lowered groupIDs).size ≤ L) :
    ∃ ds z steps, Partition f ys ys.length ds ∧ steps ≤ 35*u+9 ∧
      Returned w L P s groupIDs (29*u+6*ds.length+9) (footprint out ds.length)
        (Result src dst out f ys ds) z steps := by
  obtain ⟨ds,h,r⟩ := groupIDs_exact lay len ordered input
  obtain ⟨z,steps,path⟩ := placed r live atPC limit
  have := h.count
  have := path.bound
  exact ⟨ds,z,steps,h,by omega,path⟩

theorem sortAndGroup_placed (lay : Radix.Layout w src dst u b b)
    (bound : ∀ i, f i < 2^b) (wide : Radix.PairFits w u) (space : Space w src dst out u)
    (args : Radix.Args s.mem src dst u 1) (keys : KeysAt s.mem src f)
    (len : xs.length = u) (ids : WordsAt s.mem dst (Radix.encode xs))
    (count : s.mem 206 = (b : ℤ)) (ptr : s.mem 207 = (out : ℤ))
    (live : s.halted = false) (atPC : At P s.pc (fragment ctl (lowered sortAndGroup) s.pc))
    (limit : s.pc+(lowered sortAndGroup).size ≤ L) :
    ∃ ds z steps, Grouped f xs (Radix.passes f xs b) ds ∧ steps ≤ b*(65*u+27)+35*u+12 ∧
      Returned w L P s sortAndGroup ((b*(65*u+27)+3)+(29*u+6*ds.length+9))
        (sortGroupWrites dst out u ds.length) (SortedGroups src dst out b f xs ds) z steps := by
  obtain ⟨ds,h,r⟩ := sortAndGroup_tight lay bound wide space args keys len ids count ptr
  obtain ⟨z,steps,path⟩ := placed r live atPC limit
  have := h.partition.count.trans ((Radix.passes_perm f xs b).length_eq.trans len).le
  have := path.bound
  exact ⟨ds,z,steps,h,by omega,path⟩

end CVPRelease.Groups
