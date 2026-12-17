import ExactCVP.ReleaseSlotsResult

/-!
# Composition with the in-place stable radix sorter

The sorter is allowed to change the ID buffer. The scan preserves that
buffer from the exact intermediate memory returned by the sorter. Register
207 survives the sorter and needs no reload at the join.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Slots

variable {w : Window} {u src dst out b t : ℕ} {f : Fin u → ℕ}
variable {m v z : Memory} {xs : List (Fin u)}

/-- The full stable radix certificate remains usable at the end of the scan. -/
structure SortedSlots (src dst out b : ℕ) (f : Fin u → ℕ) (xs : List (Fin u))
    (v : Memory) : Prop where
  initial : xs.Perm (List.finRange u)
  sorted : Radix.SortedIDs src dst b f xs v
  result : Result src dst out f (Radix.passes f xs b) v

theorem SortedSlots.stored (s : SortedSlots src dst out b f xs v) :
    KeysAt v out (home f) := s.result.stored

theorem SortedSlots.partition (s : SortedSlots src dst out b f xs v) :
    Partition f (Radix.passes f xs b) (home f) := s.result.partition

theorem SortedSlots.slice (s : SortedSlots src dst out b f xs v) (i : Fin u) :
    home f i = (xs.filter fun j => decide (f j < f i)).length ∧
    multiplicity f (f i) = (xs.filter fun j => f j == f i).length ∧
    WordsAt v (dst+home f i) (Radix.encode (xs.filter fun j => f j == f i)) :=
  ⟨s.partition.rank_perm s.initial i, s.result.stable_slice s.sorted.stable i⟩

theorem SortedSlots.original_slice
    (s : SortedSlots src dst out b f (List.finRange u) v) (i : Fin u) :
    WordsAt v (dst+home f i) (Radix.encode (Pilot.B.ids f (f i))) :=
  (s.slice i).2.2

theorem afterSort_exact (lay : Layout w src dst out f) (perm : xs.Perm (List.finRange u))
    (sorted : Radix.SortedIDs src dst b f xs m) (ptr : m 207 = (out : ℤ)) :
    Exact w scan m (17*u+8) (footprint out u) (SortedSlots src dst out b f xs) := by
  have args := sorted.saved.args
  have input : Groups.Input m src dst out f (Radix.passes f xs b) :=
    ⟨args.source, args.dest, args.rows, ptr, sorted.saved.keys, sorted.output⟩
  have ord : Ordered f (Radix.passes f xs b) := ⟨sorted.perm.trans perm, sorted.ordered⟩
  refine (scan_exact lay ord input).mono (Finset.Subset.refl _) ?_
  intro v frame result
  have fr := frame.mono footprint_sub
  have high := lay.high
  have data := result.saved
  exact ⟨perm, ⟨⟨⟨data.source, data.dest, data.rows,
    (fr _ (by rw [mem_writes, mem_regs]; omega)).trans args.place⟩, data.keys⟩,
    (fr _ (by rw [mem_writes, mem_regs]; omega)).trans sorted.done, data.ids,
    sorted.perm, sorted.ordered, sorted.stable⟩, result⟩

theorem afterSort_run (lay : Layout w src dst out f) (perm : xs.Perm (List.finRange u))
    (sorted : Radix.SortedIDs src dst b f xs m) (ptr : m 207 = (out : ℤ)) :
    Runs w scan m (17*u+8) (writes out u) (SortedSlots src dst out b f xs) :=
  (afterSort_exact lay perm sorted ptr).runs.mono footprint_sub le_rfl (fun _ _ h => h)

def sortAndScan : Text := .seq Radix.sortIDs scan

def sortWrites (dst out u : ℕ) : Finset ℕ := Radix.sortWrites dst u ∪ footprint out u

theorem sortAndScan_clean : coinFree (lowered sortAndScan) = true :=
  coinFree_seq Radix.sortIDs_clean scan_clean

theorem sort_protect (lay : Radix.Layout w src dst u b b) (space : Space w src dst out u) :
    Disjoint (sortWrites dst out u) (rg src u) := by
  have high := lay.sourceHigh
  have sep := lay.separate
  have other := space.keys
  unfold apart at sep other
  apply Finset.disjoint_left.mpr
  intro x hx key
  rw [mem_rg] at key
  rcases Finset.mem_union.mp hx with sort | visit
  · simp only [Radix.sortWrites, Finset.mem_insert, Radix.mem_writes] at sort
    omega
  · have := mem_writes.mp (footprint_sub visit)
    rw [mem_regs] at this
    omega

/-- A single execution split at the actual radix return. The two frames
distinguish when the ID buffer may be modified. -/
structure Phases (w : Window) (src dst out b : ℕ) (f : Fin u → ℕ) (xs : List (Fin u))
    (m v z : Memory) (t : ℕ) : Prop where
  sort : Steps w Radix.sortIDs m v t
  budget : t ≤ b*(65*u+27)+3
  intermediate : Radix.SortedIDs src dst b f xs v
  before : SameOutside (Radix.sortWrites dst u) m v
  sortPrefix : PrefixIn Radix.sortIDs m t (Radix.sortWrites dst u)
  build : Steps w scan v z (17*u+8)
  value : SortedSlots src dst out b f xs z
  after : SameOutside (footprint out u) v z
  scanPrefix : PrefixIn scan v (17*u+8) (footprint out u)

theorem Phases.join (p : Phases w src dst out b f xs m v z t) :
    Steps w sortAndScan m z (t+(17*u+8)) ∧ SameOutside (sortWrites dst out u) m z ∧
    PrefixIn sortAndScan m (t+(17*u+8)) (sortWrites dst out u) :=
  ⟨p.sort.seq p.build, frame_union_trans p.before p.after,
    prefixIn_seq p.sort p.sortPrefix p.scanPrefix⟩

theorem sortAndScan_phases (lay : Radix.Layout w src dst u b b)
    (bound : ∀ i, f i < 2^b) (wide : Radix.PairFits w u) (space : Space w src dst out u)
    (args : Radix.Args m src dst u 1) (keys : KeysAt m src f) (perm : xs.Perm (List.finRange u))
    (ids : WordsAt m dst (Radix.encode xs)) (count : m 206 = (b : ℤ)) (ptr : m 207 = (out : ℤ)) :
    ∃ v z t, Phases w src dst out b f xs m v z t := by
  have len := perm.length_eq.trans List.length_finRange
  obtain ⟨v,t,path,cost,sorted,fr,pre⟩ :=
    Radix.sortIDs_run lay bound wide args keys len ids count
  have high := lay.destHigh
  have ptr' : v 207 = (out : ℤ) := (fr _ (by
    simp only [Radix.sortWrites, Finset.mem_insert, Radix.mem_writes]
    omega)).trans ptr
  obtain ⟨z,path',value,fr',pre'⟩ := afterSort_exact (space.layout lay bound) perm sorted ptr'
  exact ⟨v,z,t,path,cost,sorted,fr,pre,path',value,fr',pre'⟩

theorem sortAndScan_perm_run (lay : Radix.Layout w src dst u b b)
    (bound : ∀ i, f i < 2^b) (wide : Radix.PairFits w u) (space : Space w src dst out u)
    (args : Radix.Args m src dst u 1) (keys : KeysAt m src f) (perm : xs.Perm (List.finRange u))
    (ids : WordsAt m dst (Radix.encode xs)) (count : m 206 = (b : ℤ)) (ptr : m 207 = (out : ℤ)) :
    Runs w sortAndScan m (b*(65*u+27)+17*u+11) (sortWrites dst out u)
      (SortedSlots src dst out b f xs) := by
  obtain ⟨v,z,t,p⟩ := sortAndScan_phases lay bound wide space args keys perm ids count ptr
  obtain ⟨path,fr,pre⟩ := p.join
  have := p.budget
  exact ⟨z,_,path,by omega,p.value,fr,pre⟩

/-- From natural-order IDs to a resident stable index and an original-order dictionary. -/
theorem sortAndScan_run (lay : Radix.Layout w src dst u b b)
    (bound : ∀ i, f i < 2^b) (wide : Radix.PairFits w u) (space : Space w src dst out u)
    (args : Radix.Args m src dst u 1) (keys : KeysAt m src f)
    (ids : WordsAt m dst (Radix.encode (List.finRange u)))
    (count : m 206 = (b : ℤ)) (ptr : m 207 = (out : ℤ)) :
    Runs w sortAndScan m (b*(65*u+27)+17*u+11) (sortWrites dst out u)
      (SortedSlots src dst out b f (List.finRange u)) :=
  sortAndScan_perm_run lay bound wide space args keys (List.Perm.refl _) ids count ptr

end CVPRelease.Slots
