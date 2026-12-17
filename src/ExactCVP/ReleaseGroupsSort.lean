import ExactCVP.ReleaseGroupsResult

/-! Reuse a radix output directly, or compose both fixed texts. The sort
changes the ID array. The subsequent traversal only reads it. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Groups

variable {w : Window} {u src dst out k n a c j : ℕ} {f : Fin u → ℕ}
variable {m v : Memory} {ys xs : List (Fin u)} {ds : List Desc} {d : Desc}
variable {b : ℕ}

/-- The only additional allocation for grouping after a radix sort. -/
structure Space (w : Window) (src dst out u : ℕ) : Prop where
  high : 256 < out
  bound : out + 3*u ≤ w.hi
  keys : apart src u out (3*u)
  ids : apart dst u out (3*u)

theorem Space.layout (sp : Space w src dst out u) (lay : Radix.Layout w src dst u b b)
    (bound : ∀ i, f i < 2^b) : Layout w src dst out f :=
  ⟨lay.sourceHigh, lay.destHigh, sp.high, lay.sourceEnd, lay.destEnd, sp.bound, sp.keys,
    sp.ids, (lay.fits bound).keys⟩

/-- In particular the radix place, countdown, and full sorted array remain
available to the caller after the descriptor scan. -/
structure SortedGroups (src dst out b : ℕ) (f : Fin u → ℕ) (xs : List (Fin u))
    (ds : List Desc) (s : Memory) : Prop where
  sorted : Radix.SortedIDs src dst b f xs s
  result : Result src dst out f (Radix.passes f xs b) ds s
  grouped : Grouped f xs (Radix.passes f xs b) ds

theorem SortedGroups.key (h : SortedGroups src dst out b f xs ds m) (c : ℕ) :
    (∃! d, d ∈ ds ∧ d.key = c) ↔ (xs.filter (fun i => f i == c)) ≠ [] :=
  h.result.partition.stable_key h.sorted.stable c

theorem SortedGroups.slice (h : SortedGroups src dst out b f xs ds m) (hd : d ∈ ds) :
    d.len = (xs.filter (fun i => f i == d.key)).length ∧
    WordsAt m (dst+d.start) (Radix.encode (xs.filter (fun i => f i == d.key))) :=
  h.result.stable_slice h.grouped hd

theorem afterSort_exact (lay : Layout w src dst out f) (len : xs.length = u)
    (sorted : Radix.SortedIDs src dst b f xs m) (ptr : m 207 = (out : ℤ)) :
    ∃ ds, Grouped f xs (Radix.passes f xs b) ds ∧
      Runs w groupIDs m (29*u+6*ds.length+9) (footprint out ds.length)
        (SortedGroups src dst out b f xs ds) := by
  have args := sorted.saved.args
  have input : Input m src dst out f (Radix.passes f xs b) :=
    ⟨args.source, args.dest, args.rows, ptr, sorted.saved.keys, sorted.output⟩
  obtain ⟨ds,part,r⟩ :=
    groupIDs_exact lay (sorted.perm.length_eq.trans len) sorted.ordered input
  have grouped := part.grouped sorted.stable
  refine ⟨ds, grouped, r.result ?_⟩
  intro v frame result
  have fr := frame.mono footprint_sub
  have high := lay.tableHigh
  have saved := result.saved
  exact ⟨⟨⟨⟨saved.source, saved.dest, saved.rows,
    (fr _ (by rw [mem_writes]; omega)).trans args.place⟩, saved.keys⟩,
    (fr _ (by rw [mem_writes]; omega)).trans sorted.done, saved.ids,
    sorted.perm, sorted.ordered, sorted.stable⟩, result, grouped⟩

theorem afterSort_tight (lay : Layout w src dst out f) (len : xs.length = u)
    (sorted : Radix.SortedIDs src dst b f xs m) (ptr : m 207 = (out : ℤ)) :
    ∃ ds, Grouped f xs (Radix.passes f xs b) ds ∧
      Runs w groupIDs m (29*u+6*ds.length+9) (writes out ds.length)
        (SortedGroups src dst out b f xs ds) := by
  obtain ⟨ds,grouped,r⟩ := afterSort_exact lay len sorted ptr
  exact ⟨ds, grouped, r.mono footprint_sub le_rfl (fun _ _ h => h)⟩

theorem afterSort_run (lay : Layout w src dst out f) (len : xs.length = u)
    (sorted : Radix.SortedIDs src dst b f xs m) (ptr : m 207 = (out : ℤ)) :
    Runs w groupIDs m (35*u+9) (writes out u)
      (fun v => ∃ ds, SortedGroups src dst out b f xs ds v ∧
        SameOutside (footprint out ds.length) m v) := by
  obtain ⟨ds, grouped, path⟩ := afterSort_exact lay len sorted ptr
  have size := grouped.partition.count.trans (sorted.perm.length_eq.trans len).le
  exact path.mono (footprint_sub.trans (writes_mono size)) (by omega) (fun _ fr r => ⟨ds, r, fr⟩)

/-- A single fixed fragment with no intervention between sorting and grouping. -/
def sortAndGroup : Text := .seq Radix.sortIDs groupIDs

def sortGroupWrites (dst out u n : ℕ) := Radix.sortWrites dst u ∪ writes out n

theorem sortAndGroup_clean : coinFree (lowered sortAndGroup) = true :=
  coinFree_seq Radix.sortIDs_clean groupIDs_clean

/-- The radix execution supplies the exact intermediate memory for the group pass.
In particular it preserves the caller's register 207. -/
theorem sortAndGroup_tight (lay : Radix.Layout w src dst u b b)
    (bound : ∀ i, f i < 2^b) (wide : Radix.PairFits w u) (space : Space w src dst out u)
    (args : Radix.Args m src dst u 1) (keys : KeysAt m src f)
    (len : xs.length = u) (ids : WordsAt m dst (Radix.encode xs))
    (count : m 206 = (b : ℤ)) (ptr : m 207 = (out : ℤ)) :
    ∃ ds, Grouped f xs (Radix.passes f xs b) ds ∧
      Runs w sortAndGroup m ((b*(65*u+27)+3)+(29*u+6*ds.length+9))
        (sortGroupWrites dst out u ds.length) (SortedGroups src dst out b f xs ds) := by
  obtain ⟨v,t,path,cost,sorted,fr,pre⟩ :=
    Radix.sortIDs_run lay bound wide args keys len ids count
  have high := lay.destHigh
  have ptr' : v 207 = (out : ℤ) := (fr _ (by
    simp only [Radix.sortWrites, Finset.mem_insert, Radix.mem_writes]
    omega)).trans ptr
  obtain ⟨ds,grouped,z,t',path',cost',result,fr',pre'⟩ :=
    afterSort_tight (space.layout lay bound) len sorted ptr'
  exact ⟨ds, grouped, z, _, path.seq path', Nat.add_le_add cost cost', result,
    frame_union_trans fr fr', prefixIn_seq path pre pre'⟩

theorem sortAndGroup_run (lay : Radix.Layout w src dst u b b)
    (bound : ∀ i, f i < 2^b) (wide : Radix.PairFits w u) (space : Space w src dst out u)
    (args : Radix.Args m src dst u 1) (keys : KeysAt m src f)
    (len : xs.length = u) (ids : WordsAt m dst (Radix.encode xs))
    (count : m 206 = (b : ℤ)) (ptr : m 207 = (out : ℤ)) :
    Runs w sortAndGroup m (b*(65*u+27)+35*u+12) (sortGroupWrites dst out u u)
      (fun v => ∃ ds, SortedGroups src dst out b f xs ds v ∧
        SameOutside (sortGroupWrites dst out u ds.length) m v) := by
  obtain ⟨ds,grouped,r⟩ := sortAndGroup_tight lay bound wide space args keys len ids count ptr
  have size := grouped.partition.count.trans ((Radix.passes_perm f xs b).length_eq.trans len).le
  have sub : sortGroupWrites dst out u ds.length ⊆ sortGroupWrites dst out u u :=
    Finset.union_subset_union (Finset.Subset.refl _) (writes_mono size)
  exact r.mono sub (by omega) (fun _ fr result => ⟨ds,result,fr⟩)

end CVPRelease.Groups
