import ExactCVP.ReleaseChronologyTree

/-!
# Independence of the numbering of addresses

The two finite executions synchronize directly. This comparison preserves
all output IDs, triggers, stopping points and visit counts, and does not
require any decidable equality on keys.
-/

namespace CVPRelease.Chronology

open CVP.PairStream

variable {u m : ℕ} {α κ : Type*} {a b : Layout u} {key : Fin u → κ}

theorem Layout.Exact.reindex (ha : a.Exact key) (hb : b.Exact key) :
    a.Exact b.addr :=
  fun i j => (ha i j).trans (hb.addr_eq i j).symm

theorem midScan_reindex (h : a.Exact b.addr) (side : Fin u → Bool)
    (is : List (Fin u)) {s t : Fin u → First u} (hs : Mirrors a b.addr id s t) :
    midScan a side s is = midScan b side t is := by
  induction is generalizing s t with
  | nil => rfl
  | cons i is ih =>
    have e : s (a.addr i) = t (b.addr i) := hs i
    have hn := hs.write h i (x := ((t (b.addr i)).arrive (side i) i).1) rfl
    simp only [midScan, midStep, e]
    rw [ih hn, id_eq]

theorem rootScan_reindex (h : a.Exact b.addr) (side : Fin u → Bool)
    (B : ℕ) (is : List (Fin u)) {s t : Fin u → Rows u} (hs : Mirrors a b.addr id s t) :
    rootScan a side B s is = rootScan b side B t is := by
  induction is generalizing B s t with
  | nil => cases B <;> rfl
  | cons i is ih =>
    cases B with
    | zero => rfl
    | succ B =>
      have e : s (a.addr i) = t (b.addr i) := hs i
      have hn := hs.write h i (x := ((t (b.addr i)).arrive (side i) i (B + 1)).1) rfl
      simp only [rootScan, rootStep, e]
      rw [ih _ hn, id_eq]

theorem middlePass_reindex (ha : a.Exact key) (hb : b.Exact key) (side : Fin u → Bool) :
    middlePass a side = middlePass b side :=
  midScan_reindex (ha.reindex hb) side _ (fun _ => rfl)

theorem rootPass_reindex (ha : a.Exact key) (hb : b.Exact key) (side : Fin u → Bool) (B : ℕ) :
    rootPass a side B = rootPass b side B :=
  rootScan_reindex (ha.reindex hb) side B _ (fun _ => rfl)

variable (R : Rules α κ) (P Q : Plan m κ)

/-- The entire work trace is invariant under reindexing all levels.
This comparison also holds on ragged lists. -/
theorem peel_reindex (B n : ℕ) (xs : List (Record m α))
    (hp : IndexedOn R P n xs) (hq : IndexedOn R Q n xs) :
    peel R P B n xs = peel R Q B n xs := by
  induction n generalizing xs with
  | zero =>
    let v := columns (xs.map (direct R))
    have e := rootPass_reindex (a := P.top v.key) (b := Q.top v.key)
      (key := v.key) hp hq v.side B
    have er : regroupRoot R P.top B xs = regroupRoot R Q.top B xs :=
      congrArg (Report.map (decode v.key v.value)) e
    rw [peel, peel, er]
  | succ n ih =>
    rw [IndexedOn] at hp hq
    obtain ⟨hp, hp'⟩ := hp
    obtain ⟨hq, hq'⟩ := hq
    let v := columns (entries R xs)
    have e := middlePass_reindex hp hq v.side
    have em : regroupLayer R (P.middle n) xs = regroupLayer R (Q.middle n) xs :=
      congrArg (Report.map (forward R ∘ decode v.key v.value)) e
    rw [em] at hp'
    rw [peel, peel, em, ih _ hp' hq']

theorem regroup_reindex (n T B : ℕ) (xs : List (Record m α))
    (hp : IndexedOn R P n (xs.take T)) (hq : IndexedOn R Q n (xs.take T)) :
    regroup R P n T B xs = regroup R Q n T B xs :=
  congrArg (Evaluation.map (emit R)) (peel_reindex R P Q B n (xs.take T) hp hq)

end CVPRelease.Chronology
