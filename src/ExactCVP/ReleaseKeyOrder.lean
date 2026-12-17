import ExactCVP.ReleaseTileRowsMeter
import ExactCVP.ReleaseStableLastOrder
import ExactCVP.ReleaseSlotsSort

/-! # Exact order and provenance of the physical dense-search groups -/
namespace CVPRelease.KeyOrder
open Twice TileRows
open StableLast (lastIDs)
open Slots (home)
open LinftySVP.Algorithm (Memory)
open RSA.RAM.Lib (WordsAt)

variable {α : Type} {m n : ℕ}

theorem keep_eq (g : α → Fin m → ℤ) (xs : List α) :
    keepRows g xs = xs.pwFilter (fun x y => g x ≠ g y) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have test : ((keepRows g xs).any fun y =>
        (List.finRange m).all fun j => decide (g y j = g x j)) = true ↔
        ¬ ∀ y ∈ keepRows g xs, g x ≠ g y := by
      simp only [List.any_eq_true,List.all_eq_true,List.mem_finRange,forall_const,
        decide_eq_true_eq,← funext_iff]
      push Not
      simp only [eq_comm]
    by_cases h : ∀ y ∈ keepRows g xs, g x ≠ g y
    · have pass := h
      rw [ih] at pass
      rw [List.pwFilter_cons_of_pos pass,← ih]
      change (if (keepRows g xs).any (fun y =>
        (List.finRange m).all fun j => decide (g y j = g x j)) then keepRows g xs
        else x :: keepRows g xs) = _
      rw [ite_eq_right (mt test.mp (not_not.mpr h))]
    · have fail := h
      rw [ih] at fail
      rw [List.pwFilter_cons_of_neg fail,← ih]
      change (if (keepRows g xs).any (fun y =>
        (List.finRange m).all fun j => decide (g y j = g x j)) then keepRows g xs
        else x :: keepRows g xs) = _
      rw [ite_eq_left (test.mpr h)]

/-- Equal projected values can have distinct sources. The exact last
payload is retained, including on the two independent projections. -/
theorem payload (xs : List α) (g : α → Fin m → ℤ) {f : Fin xs.length → ℕ}
    (hf : ∀ i j, f i = f j ↔ g (xs.get i) = g (xs.get j)) :
    (lastIDs f).map xs.get = keepRows g xs := by
  rw [keep_eq]
  exact StableLast.map_get_pwFilter xs _ (fun i j => not_congr (hf i j))

variable {raw : List (Pair n)} {f : Fin raw.length → ℕ} {v : Memory}
    {src dst out b : ℕ}
    (same : ∀ i j, f i = f j ↔ key (raw.get i) = key (raw.get j))
include same

theorem keys : (lastIDs f).map (fun i => key (raw.get i)) = chosen raw := by
  rw [chosen,← payload raw key same,List.map_map]; rfl

theorem group (i : Fin raw.length) :
    (Pilot.B.ids f (f i)).map raw.get = selectPairs raw (key (raw.get i)) := by
  unfold selectPairs
  let test := fun p : Pair n =>
    (List.finRange n).all fun j => decide (label p.1 p.2 j = key (raw.get i) j)
  have eq : (fun j => f j == f i) = test ∘ raw.get := by
    funext j
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,test,beq_iff_eq,same,List.all_eq_true,List.mem_finRange,
      forall_const,key,funext_iff]
    exact forall_congr' (fun _ => decide_eq_true_iff.symm)
  change ((List.finRange raw.length).filter (fun j => f j == f i)).map raw.get = raw.filter test
  rw [eq,← List.filter_map,List.map_get_finRange]

theorem schedule :
    (lastIDs f).map (fun i => (Pilot.B.ids f (f i)).map raw.get) =
      (chosen raw).map (selectPairs raw) := by
  rw [← keys same,List.map_map]
  exact List.map_congr_left (fun i _ => group same i)

/-- Return the actual pointer at the requested occurrence, the exact length
and the contiguous sequence of source IDs in the sorted buffer. -/
theorem physical (slots : Slots.SortedSlots src dst out b f (List.finRange raw.length) v)
    (i : Fin raw.length) :
    v (out+i.val) = (home f i : ℤ) ∧
    (selectPairs raw (key (raw.get i))).length = Slots.multiplicity f (f i) ∧
    ∃ ids, WordsAt v (dst+home f i) (Radix.encode (u := raw.length) ids) ∧
      ids.map raw.get = selectPairs raw (key (raw.get i)) :=
  ⟨slots.stored i,by rw [← group same,List.length_map]; rfl,
    _,slots.original_slice i,group same i⟩

#print axioms payload
#print axioms schedule
#print axioms physical
end CVPRelease.KeyOrder
