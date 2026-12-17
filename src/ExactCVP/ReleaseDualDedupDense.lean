import ExactCVP.ReleaseDualDedupCost

/-! # Exact cardinalities, chronological order, and recovery of both payload words -/

namespace CVPRelease.DualDedup

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Split (IntTable)
open DedupPayload (autoDedup dataWidth autoTicksFor autoRate)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Edge (TableAt FitsTable)

variable {W : Window} {x y p F r m u n a k : ℕ} {s v z : Memory}
  {X Y : IntTable r m} {D : IntTable r 2}

variable {ids : Pairs r u}

theorem kept_order (X : IntTable r m) :
    (kept X).map X = TableRows.distinct (List.ofFn X) :=
  DistinctRows.chosen_order (DedupPayload.dataWidth_fits X)

theorem kept_card (X : IntTable r m) : (kept X).length = (List.ofFn X).toFinset.card := by
  have e := List.toFinset_card_of_nodup (TableRows.distinct_nodup (List.ofFn X))
  rw [← kept_order, List.length_map, kept_order, TableRows.distinct_eq] at e
  simpa using e.symm

theorem kept_strict (X : IntTable r m) : StrictMono (kept X).get :=
  List.pairwise_iff_get.mp (StableLast.lastIDs_strict _)

theorem greatest (X : IntTable r m) (j : Fin (kept X).length) (a : Fin r)
    (eq : X a = X ((kept X).get j)) : a ≤ (kept X).get j :=
  le_of_not_gt fun lt => (DistinctRows.mem_chosen (DedupPayload.dataWidth_fits X) _).mp
    (List.get_mem _ j) a lt eq.symm

theorem Dense.increasing (h : Dense F X D v) (j k : Fin (kept X).length) (lt : j < k) :
    v (positions F r+j.val) < v (positions F r+k.val) := by
  rw [h.pos, h.pos]
  exact Int.ofNat_lt.mpr (kept_strict X lt)

/-- The rank is unique. The source position is maximal among *all* equal rows,
regardless of the words associated with them. -/
theorem Dense.last (h : Dense F X D v) (a : Fin r) :
    ∃! j : Fin (kept X).length,
      let i := (kept X).get j
      X i = X a ∧ v (positions F r+j.val) = (i.val : ℤ) ∧
      (∀ b, X b = X a → b ≤ i) ∧
      (∀ c : Fin m, v (rows F r+j.val*m+c.val) = X a c) ∧
      v (payload F r m+j.val*2) = D i 0 ∧ v (payload F r m+j.val*2+1) = D i 1 := by
  have hit : X a ∈ (kept X).map X := by
    rw [kept_order, TableRows.mem_distinct]
    exact List.mem_ofFn.mpr ⟨a, rfl⟩
  obtain ⟨i, hi, eq⟩ := List.mem_map.mp hit
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hi
  refine ⟨j, ⟨eq, h.pos j, fun b hb => greatest X j b (hb.trans eq.symm),
    fun c => (h.data j c).trans (congrFun eq c), h.ids j 0, h.ids j 1⟩, ?_⟩
  intro k hk
  apply (kept_strict X).injective
  exact le_antisymm (greatest X j _ (hk.1.trans eq.symm)) (hk.2.2.1 _ eq)

/-- The two gathers read exactly the source words of the same last occurrence. -/
theorem Dense.copied (h : Dense F X D v) (data : TableAt s x X) (pairs : TableAt s p D)
    (j : Fin (kept X).length) :
    let i := (kept X).get j
    (∀ c : Fin m, v (rows F r+j.val*m+c.val) = s (x+i.val*m+c.val)) ∧
    ∀ c : Fin 2, v (payload F r m+j.val*2+c.val) = s (p+i.val*2+c.val) :=
  ⟨fun c => (h.data j c).trans (data _ c).symm, fun c => (h.ids j c).trans (pairs _ c).symm⟩

theorem Dense.typed (h : Dense F X (idTable ids) v) :
    IdsAt v (payload F r m) (ids ∘ (kept X).get) :=
  fun j => ⟨h.ids j 0, h.ids j 1⟩

theorem Dense.words (h : Dense F X D v) :
    WordsAt v (positions F r) ((kept X).map fun i => (i.val : ℤ)) ∧
    WordsAt v (rows F r) (List.ofFn (fun k : Fin ((kept X).length*m) =>
      X ((kept X).get k.divNat) k.modNat)) ∧
    WordsAt v (payload F r m) (List.ofFn (fun k : Fin ((kept X).length*2) =>
      D ((kept X).get k.divNat) k.modNat)) :=
  ⟨Radix.ids_iff.mp (fun j hj => h.pos ⟨j,hj⟩),
    Edge.rowAt_iff_words.mp (Edge.tableAt_iff_flat.mp h.data),
    Edge.rowAt_iff_words.mp (Edge.tableAt_iff_flat.mp h.ids)⟩

theorem Dense.views {c : ℕ} (h : Dense F X D v) (len : v c = ((kept X).length : ℤ)) :
    List.ofFn (Edge.tableView v (rows F r) (v c).toNat m) = TableRows.distinct (List.ofFn X) ∧
    List.ofFn (Edge.tableView v (payload F r m) (v c).toNat 2) = (kept X).map D := by
  rw [len, Int.toNat_natCast]
  have data : Edge.tableView v (rows F r) (kept X).length m = X ∘ (kept X).get :=
    funext fun i => funext (h.data i)
  have ids : Edge.tableView v (payload F r m) (kept X).length 2 = D ∘ (kept X).get :=
    funext fun i => funext (h.ids i)
  rw [data, ids, ← List.map_ofFn, ← List.map_ofFn, List.ofFn_get, kept_order]
  exact ⟨rfl, rfl⟩

theorem Result.cards (out : Result F X Y D v) :
    v 235 = ((List.ofFn X).toFinset.card : ℤ) ∧ v 22 = ((List.ofFn Y).toFinset.card : ℤ) := by
  rw [← kept_card, ← kept_card]
  exact ⟨out.w.count, out.z.count⟩

/-- The four physical views, with lengths and bases taken from the exit memory. -/
theorem Result.views (out : Result F X Y D v) :
    List.ofFn (Edge.tableView v (v 236).toNat (v 235).toNat m) = TableRows.distinct (List.ofFn X) ∧
    List.ofFn (Edge.tableView v (v 237).toNat (v 235).toNat 2) = (kept X).map D ∧
    List.ofFn (Edge.tableView v (v 217).toNat (v 22).toNat m) = TableRows.distinct (List.ofFn Y) ∧
    List.ofFn (Edge.tableView v (v 221).toNat (v 22).toNat 2) = (kept Y).map D := by
  simp only [out.w.dest, out.w.ids, out.z.dest, out.z.ids, Int.toNat_natCast]
  obtain ⟨data, ids⟩ := out.mid.views out.w.count
  exact ⟨data, ids, out.delta.views out.z.count⟩

theorem Result.typed (out : Result F X Y (idTable ids) v) :
    IdsAt v (v 237).toNat (ids ∘ (kept X).get) ∧
    IdsAt v (v 221).toNat (ids ∘ (kept Y).get) := by
  simp only [out.w.ids, out.z.ids, Int.toNat_natCast]
  exact ⟨out.mid.typed, out.delta.typed⟩

#print axioms kept_order
#print axioms kept_card
#print axioms kept_strict
#print axioms greatest
#print axioms Dense.increasing
#print axioms Dense.last
#print axioms Dense.copied
#print axioms Dense.typed
#print axioms Dense.views
#print axioms Dense.words
#print axioms Result.views
#print axioms Result.cards
#print axioms Result.typed

end CVPRelease.DualDedup
