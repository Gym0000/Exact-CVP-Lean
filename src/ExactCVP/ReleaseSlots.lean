import ExactCVP.ReleaseGroups
import ExactCVP.ReleaseSlotsCases
import ExactCVP.ReleaseSlotsSchedule

/-!
# First sorted offsets by original identifier

Use `scan_run` for an ordered permutation or `scan_radix_run` for resident
radix output. The scan takes exactly `17*u + 8` instructions. Register 200
points to the keys, 201 to the ordered IDs, 202 holds the count, and 207
points to an arbitrary disjoint destination of `u` words. The only other
writes are to 20, 21, 23 through 29, and the compiler control cell.
`scan_trace` and `schedule_indirect` give the exact sequence of effective
load and store addresses. `stores_once` proves that every ID is served once.

`Result.stored` gives `Pilot.B.KeysAt` for the canonical function `home f`.
`Result.partition` gives rank, order, first occurrence and disjoint interval
laws. `scan_dictionary` packages these with the stable original slices.
`lookup_run` reads the offset for a supplied original ID in two instructions.

`sortAndScan_run` starts with natural-order IDs. `sortAndScan_perm_run` allows
any initial permutation. The placement theorems below expose actual charged
runs and preservation of the sources at every intermediate clock.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Slots

variable {w : Window} {u src dst out b L k : ℕ} {f : Fin u → ℕ}
variable {s q z : State} {P : Program} {ys xs : List (Fin u)}

theorem Exact.placed {t : Text} {E : Finset ℕ} {post : Memory → Prop}
    (path : Exact w t s.mem k E post) (live : s.halted = false)
    (atPC : At P s.pc (fragment ctl (lowered t) s.pc)) (limit : s.pc+(lowered t).size ≤ L) :
    ∃ z, Groups.Returned w L P s t k E post z k := by
  obtain ⟨v,steps,value,fr,pre⟩ := path
  obtain ⟨z,mem,pc,running,all⟩ := steps s rfl
  have span := all P live atPC L limit
  exact ⟨z,pc,running live,span,le_rfl,span.time,mem.symm ▸ value,by rwa [mem],
    pre,pre P s rfl live atPC⟩

/-- Intermediate states, including the return, still hold the complete
input buffers and all four argument registers. -/
theorem scan_sources (lay : Layout w src dst out f) (len : ys.length = u)
    (input : Groups.Input s.mem src dst out f ys)
    (bounded : WritePrefix P s k (footprint out u)) :
    ∀ j ≤ k, ∀ v ∈ (run P j s).support, Groups.Input v.mem src dst out f ys :=
  fun j hj v hv => save_input lay len input ((bounded.frame j hj v hv).mono footprint_sub)

/-- No alignment restriction on the caller's placement. The result, time
bound, write prefix and source protection refer to the identical path. -/
theorem scan_placed (lay : Layout w src dst out f) (ord : Ordered f ys)
    (input : Groups.Input s.mem src dst out f ys) (live : s.halted = false)
    (atPC : At P s.pc (fragment ctl (lowered scan) s.pc))
    (limit : s.pc+(lowered scan).size ≤ L) :
    ∃ z, Groups.Returned w L P s scan (17*u+8) (footprint out u)
      (Result src dst out f ys) z (17*u+8) ∧
      Observed P s (schedule src dst out ys) ∧
      ∀ j ≤ 17*u+8, ∀ v ∈ (run P j s).support, Groups.Input v.mem src dst out f ys := by
  obtain ⟨z,r⟩ := (scan_exact lay ord input).placed live atPC limit
  exact ⟨z,r,scan_trace lay ord input P s rfl live atPC,scan_sources lay ord.length input r.writes⟩

/-- The split at `q` gives a second protection guarantee for the final
sorted ID buffer. The key buffer is protected across both phases. -/
structure PlacedSort (w : Window) (L : ℕ) (P : Program) (s : State) (src dst out b : ℕ)
    (f : Fin u → ℕ) (xs : List (Fin u)) (q z : State) (t : ℕ) : Prop where
  sort : Groups.Returned w L P s Radix.sortIDs (b*(65*u+27)+3) (Radix.sortWrites dst u)
    (Radix.SortedIDs src dst b f xs) q t
  build : Groups.Returned w L P q scan (17*u+8) (footprint out u)
    (SortedSlots src dst out b f xs) z (17*u+8)
  total : Groups.Returned w L P s sortAndScan (b*(65*u+27)+17*u+11) (sortWrites dst out u)
    (SortedSlots src dst out b f xs) z (t+(17*u+8))
  trace : Observed P q (schedule src dst out (Radix.passes f xs b))
  keys : ∀ j ≤ t+(17*u+8), ∀ v ∈ (run P j s).support, KeysAt v.mem src f
  inputs : ∀ j ≤ 17*u+8, ∀ v ∈ (run P j q).support,
    Groups.Input v.mem src dst out f (Radix.passes f xs b)

theorem sortAndScan_perm_placed (lay : Radix.Layout w src dst u b b)
    (bound : ∀ i, f i < 2^b) (wide : Radix.PairFits w u) (space : Space w src dst out u)
    (args : Radix.Args s.mem src dst u 1) (keys : KeysAt s.mem src f)
    (perm : xs.Perm (List.finRange u)) (ids : WordsAt s.mem dst (Radix.encode xs))
    (count : s.mem 206 = (b : ℤ)) (ptr : s.mem 207 = (out : ℤ))
    (live : s.halted = false) (atPC : At P s.pc (fragment ctl (lowered sortAndScan) s.pc))
    (limit : s.pc+(lowered sortAndScan).size ≤ L) :
    ∃ q z t, PlacedSort w L P s src dst out b f xs q z t := by
  obtain ⟨v,m,t,p⟩ := sortAndScan_phases lay bound wide space args keys perm ids count ptr
  obtain ⟨q,hq,pc,liveQ,first⟩ := p.sort s rfl
  obtain ⟨z,hz,pc',liveZ,last⟩ := p.build q hq
  change s.pc+((lowered Radix.sortIDs).size+(lowered scan).size) ≤ L at limit
  have head := first P live atPC.first L (by omega)
  have atQ : At P q.pc (fragment ctl (lowered scan) q.pc) := pc.symm ▸ atPC.second
  have tail := last P (liveQ live) atQ L (by omega)
  have full := head.join tail
  have value : SortedSlots src dst out b f xs z.mem := hz.symm ▸ p.value
  have budget := p.budget
  have cost : t+(17*u+8) ≤ b*(65*u+27)+17*u+11 := by omega
  have pre := p.join.2.2
  have writesAll := pre P s rfl live atPC
  have preQ : PrefixIn scan q.mem (17*u+8) (footprint out u) := by rw [hq]; exact p.scanPrefix
  have writesQ := preQ P q rfl (liveQ live) atQ
  have high := lay.destHigh
  have ptr' : v 207 = (out : ℤ) := (p.before _ (by
    simp only [Radix.sortWrites, Finset.mem_insert, Radix.mem_writes]
    omega)).trans ptr
  have saved := p.intermediate.saved
  have input : Groups.Input q.mem src dst out f (Radix.passes f xs b) := by
    rw [hq]
    exact ⟨saved.args.source,saved.args.dest,saved.args.rows,ptr',saved.keys,p.intermediate.output⟩
  have scanLayout := space.layout lay bound
  refine ⟨q,z,t,⟨pc, liveQ live, head, budget,
    head.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ budget) _),
    hq.symm ▸ p.intermediate, by rw [hq]; exact p.before,
    p.sortPrefix, p.sortPrefix P s rfl live atPC.first⟩,
    ⟨pc', liveZ (liveQ live), tail, le_rfl, tail.time, value,
      by rw [hq,hz]; exact p.after, preQ, writesQ⟩,
    ⟨?_, liveZ (liveQ live), full, cost,
      full.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _), value,
      by rw [hz]; exact p.join.2.1, pre, writesAll⟩,
    scan_trace scanLayout value.result.ordered input P q rfl (liveQ live) atQ, ?_,
    scan_sources scanLayout value.result.ordered.length input writesQ⟩
  · rw [pc',pc,Nat.add_assoc]
    rfl
  · intro j hj r hr i
    have outside : src+i.val ∉ sortWrites dst out u := fun hit =>
      Finset.disjoint_left.mp (sort_protect lay space) hit (mem_rg.mpr ⟨by omega,by omega⟩)
    exact (writesAll.frame j hj r hr _ outside).trans (keys i)

theorem sortAndScan_placed (lay : Radix.Layout w src dst u b b)
    (bound : ∀ i, f i < 2^b) (wide : Radix.PairFits w u) (space : Space w src dst out u)
    (args : Radix.Args s.mem src dst u 1) (keys : KeysAt s.mem src f)
    (ids : WordsAt s.mem dst (Radix.encode (List.finRange u)))
    (count : s.mem 206 = (b : ℤ)) (ptr : s.mem 207 = (out : ℤ))
    (live : s.halted = false) (atPC : At P s.pc (fragment ctl (lowered sortAndScan) s.pc))
    (limit : s.pc+(lowered sortAndScan).size ≤ L) :
    ∃ q z t, PlacedSort w L P s src dst out b f (List.finRange u) q z t :=
  sortAndScan_perm_placed lay bound wide space args keys (List.Perm.refl _) ids count ptr
    live atPC limit

end CVPRelease.Slots
