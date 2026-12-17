import ExactCVP.ReleaseGroupOrderProgram

/-!
# Decoding the two outputs together

The IDs in every slice are increasing. The slices in chronological order
form a permutation of all source IDs, with each source used exactly once.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.GroupOrder
open Slots (home)
open StableLast (Area lastIDs)

variable {w : Window} {u src dst tab stop out b k : ℕ} {f : Fin u → ℕ}
variable {m v z : Memory} {i : Fin u} {xs ys : List (Fin u)}

/-- Flatten a table of offset-length pairs into adjacent integer words. -/
def encodePairs (ds : List (ℕ × ℕ)) : List ℤ := ds.flatMap fun d => [(d.1 : ℤ), (d.2 : ℤ)]

theorem encodePairs_length (ds : List (ℕ × ℕ)) : (encodePairs ds).length = 2*ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp [encodePairs] at ih ⊢
    omega

theorem pairs_words {ds : List (ℕ × ℕ)}
    (h : ∀ j (hj : j < ds.length), PairAt m (out+2*j) ds[j]) :
    WordsAt m out (encodePairs ds) := by
  induction ds generalizing out with
  | nil => exact wordsAt_nil _ _
  | cons d ds ih =>
    have head : PairAt m out d := h 0 (by simp)
    change WordsAt m out ((d.1 : ℤ) :: (d.2 : ℤ) :: encodePairs ds)
    rw [wordsAt_cons,wordsAt_cons]
    refine ⟨head.1,head.2,ih ?_⟩
    intro j hj
    rw [show out+1+1+2*j = out+2*(j+1) by omega]
    exact h (j+1) (by simpa using hj)

theorem representative_mem (f : Fin u → ℕ) (i : Fin u) : representative f i ∈ lastIDs f := by
  rw [StableLast.mem_lastIDs]
  exact fun j lt e => lt.not_ge (representative_max f i j (e.symm.trans (representative_key f i)))

/-- Visiting each returned slice once exhausts the original stream exactly. -/
theorem groups_perm (f : Fin u → ℕ) :
    ((lastIDs f).flatMap fun i => Pilot.B.ids f (f i)).Perm (List.finRange u) := by
  have unique : (lastIDs f).Pairwise (fun i j => f i ≠ f j) := List.pairwise_pwFilter _
  have nd : ((lastIDs f).flatMap fun i => Pilot.B.ids f (f i)).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun _ _ => (List.nodup_finRange u).filter _, ?_⟩
    apply unique.imp
    intro a b ne x hi hj
    have hx : f x = f a := beq_iff_eq.mp (List.mem_filter.mp hi).2
    have hy : f x = f b := beq_iff_eq.mp (List.mem_filter.mp hj).2
    exact ne (hx.symm.trans hy)
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange u)).mpr
  intro i
  exact iff_of_true (List.mem_flatMap.mpr ⟨representative f i, representative_mem f i,
    by simp [Pilot.B.ids, representative_key]⟩) (List.mem_finRange i)

theorem total_length (f : Fin u → ℕ) : ((descriptors f).map Prod.snd).sum = u := by
  have len := (groups_perm f).length_eq.trans List.length_finRange
  rw [List.length_flatMap] at len
  rw [descriptors,List.map_map]
  exact len

theorem descriptor_disjoint (f : Fin u → ℕ) :
    (descriptors f).Pairwise (fun d e => Disjoint (rg d.1 d.2) (rg e.1 e.2)) := by
  have unique : (lastIDs f).Pairwise (fun i j => f i ≠ f j) := List.pairwise_pwFilter _
  exact List.pairwise_map.mpr (unique.imp fun ne => Slots.intervals_disjoint ne)

theorem descriptor_valid (f : Fin u → ℕ) :
    ∀ d ∈ descriptors f, 0 < d.2 ∧ d.1+d.2 ≤ u := by
  intro d hd
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
  exact ⟨Slots.multiplicity_pos f i,Slots.home_bound f i⟩

/-- The exact pair at each physical slot in chronological order. -/
theorem Result.pair (h : Result src dst tab stop out b f m) (j : ℕ)
    (hj : j < (lastIDs f).length) :
    m (out+2*j) = (home f (lastIDs f)[j] : ℤ) ∧
    m (out+2*j+1) = (Slots.multiplicity f (f (lastIDs f)[j]) : ℤ) :=
  h.buffer.pairs j hj

theorem Result.words (h : Result src dst tab stop out b f m) :
    m 22 = ((lastIDs f).length : ℤ) ∧
    WordsAt m dst (Radix.encode (Radix.passes f (List.finRange u) b)) ∧
    WordsAt m out (encodePairs (descriptors f)) := by
  refine ⟨h.buffer.count,h.slots.sorted.output,pairs_words ?_⟩
  intro j hj
  unfold descriptors at hj ⊢
  rw [List.getElem_map]
  exact h.buffer.pairs j (by simpa using hj)

/-- The pair has the length of a stable original-order filter. Its final
word contains the original ID that caused this pair to be emitted. -/
theorem Result.slice (h : Result src dst tab stop out b f m) (j : ℕ)
    (hj : j < (lastIDs f).length) :
    let i := (lastIDs f)[j]
    let ids := Pilot.B.ids f (f i)
    m (out+2*j) = (home f i : ℤ) ∧ m (out+2*j+1) = (ids.length : ℤ) ∧
    WordsAt m (dst+home f i) (Radix.encode ids) ∧ ids.Pairwise (· < ·) ∧
    m (dst+finalOffset f i) = (i.val : ℤ) := by
  let i := (lastIDs f)[j]
  have eq : i = representative f i := (representative_iff f i).mpr (List.getElem_mem hj)
  exact ⟨(h.pair j hj).1,(h.pair j hj).2,h.slots.original_slice i,
    (List.pairwise_lt_finRange u).filter _, (read_representative h.slots i).trans
      (congrArg (fun x : Fin u => (x.val : ℤ)) eq.symm)⟩

/-- Every sorted position belongs to exactly one physical pair. -/
theorem Result.cover (h : Result src dst tab stop out b f m) (hk : k < u) :
    ∃! j : Fin (lastIDs f).length,
      m (out+2*j.val) ≤ (k : ℤ) ∧ (k : ℤ) < m (out+2*j.val) + m (out+2*j.val+1) := by
  let ys := Radix.passes f (List.finRange u) b
  have ord := h.slots.result.ordered
  have lt : k < ys.length := hk.trans_eq ord.length.symm
  have iff (j : Fin (lastIDs f).length) :
      (m (out+2*j.val) ≤ (k : ℤ) ∧ (k : ℤ) < m (out+2*j.val) + m (out+2*j.val+1)) ↔
      f ys[k] = f ((lastIDs f).get j) := by
    rw [(h.pair _ j.isLt).1,(h.pair _ j.isLt).2,
      ← h.slots.partition.interval _ _ lt,mem_rg, List.get_eq_getElem]
    omega
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp (representative_mem f ys[k])
  have key : f ys[k] = f ((lastIDs f).get j) := by rw [hj,representative_key f]
  refine ⟨j,(iff j).mpr key,?_⟩
  intro l hl
  have same := ((iff l).mp hl).symm.trans key
  have ne : (lastIDs f).Pairwise (fun i j => f i ≠ f j) := List.pairwise_pwFilter _
  rcases lt_trichotomy l j with left | eq | right
  · exact False.elim ((ne.rel_get_of_lt left) same)
  · exact eq
  · exact False.elim ((ne.rel_get_of_lt right) same.symm)

#print axioms encodePairs
#print axioms groups_perm
#print axioms total_length
#print axioms descriptor_disjoint
#print axioms Result.words
#print axioms Result.slice
#print axioms Result.cover

end CVPRelease.GroupOrder
