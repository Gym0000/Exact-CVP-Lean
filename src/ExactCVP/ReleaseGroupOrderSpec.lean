import ExactCVP.ReleaseStableLastBounds
import ExactCVP.ReleaseSlots

/-!
# Locating the last original occurrence from a stable slice

Use the inclusive end of each nonempty interval. Stability makes the ID at
this index the greatest original ID with that key. This lets a forward scan
decide the right-to-left filter with three indexed reads per row.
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

/-- Offset of the last word of the slice containing record `i`. -/
def finalOffset (f : Fin u → ℕ) (i : Fin u) := home f i + (Slots.multiplicity f (f i) - 1)

theorem offset_succ (f : Fin u → ℕ) (i : Fin u) :
    finalOffset f i + 1 = home f i + Slots.multiplicity f (f i) := by
  have := Slots.multiplicity_pos f i
  unfold finalOffset
  omega

theorem offset_lt (f : Fin u → ℕ) (i : Fin u) : finalOffset f i < u :=
  (offset_succ f i).trans_le (Slots.home_bound f i)

theorem end_slot (ord : Slots.Ordered f ys) (hk : k < ys.length) (i : Fin u) :
    home f i = home f ys[k] ↔ home f i ≤ k ∧ k ≤ finalOffset f i := by
  rw [Slots.home_eq_iff, eq_comm, ← (Slots.home_partition ord).interval i k hk, mem_rg]
  have := offset_succ f i
  omega

theorem last_index (f : Fin u → ℕ) (i : Fin u) :
    Slots.multiplicity f (f i) - 1 < (Pilot.B.ids f (f i)).length := by
  change Slots.multiplicity f (f i) - 1 < Slots.multiplicity f (f i)
  have := Slots.multiplicity_pos f i
  omega

/-- ID at the end of the original stable filter. -/
def representative (f : Fin u → ℕ) (i : Fin u) : Fin u :=
  (Pilot.B.ids f (f i)).getLastD i

theorem representative_eq (f : Fin u → ℕ) (i : Fin u) :
    representative f i = (Pilot.B.ids f (f i))[Slots.multiplicity f (f i)-1]'(last_index f i) := by
  have h := List.ne_nil_of_length_pos (show 0 < (Pilot.B.ids f (f i)).length from
    Slots.multiplicity_pos f i)
  have eq : ∀ l : List (Fin u), ∀ hn : l ≠ [], l.getLastD i = l.getLast hn := by
    rintro (_ | ⟨x, t⟩) hn
    · contradiction
    · rfl
  rw [representative, eq _ h, List.getLast_eq_getElem]
  rfl

theorem representative_key (f : Fin u → ℕ) (i : Fin u) : f (representative f i) = f i := by
  have mem : representative f i ∈ Pilot.B.ids f (f i) := by
    rw [representative_eq]
    exact List.getElem_mem _
  exact beq_iff_eq.mp (List.mem_filter.mp mem).2

theorem representative_max (f : Fin u → ℕ) (i j : Fin u) (eq : f j = f i) :
    j ≤ representative f i := by
  rw [representative_eq]
  have mem : j ∈ Pilot.B.ids f (f i) := by simp [Pilot.B.ids,eq]
  have ord : (Pilot.B.ids f (f i)).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange u).filter _
  obtain ⟨l,hl,rfl⟩ := List.mem_iff_getElem.mp mem
  change l < Slots.multiplicity f (f i) at hl
  by_cases he : l = Slots.multiplicity f (f i)-1
  · subst l
    exact le_rfl
  exact (List.pairwise_iff_getElem.mp ord _ _ hl (last_index f i) (by omega)).le

theorem representative_iff (f : Fin u → ℕ) (i : Fin u) :
    i = representative f i ↔ i ∈ lastIDs f := by
  rw [StableLast.mem_lastIDs]
  constructor
  · intro same j lt eq
    exact lt.not_ge ((representative_max f i j eq.symm).trans_eq same.symm)
  · intro last
    exact le_antisymm (representative_max f i i rfl)
      (le_of_not_gt fun lt => last _ lt (representative_key f i).symm)

theorem read_representative (data : Slots.SortedSlots src dst tab b f (List.finRange u) m)
    (i : Fin u) : m (dst+finalOffset f i) = ((representative f i).val : ℤ) := by
  rw [finalOffset, ← Nat.add_assoc, representative_eq]
  exact Radix.ids_iff.mpr (data.original_slice i) _ (last_index f i)

/-- Signed guard used by the machine. Its value is at most one. -/
def test (f : Fin u → ℕ) (i : Fin u) : ℤ := (i.val : ℤ) + 1 - (representative f i).val

theorem test_pos (f : Fin u → ℕ) (i : Fin u) : 0 < test f i ↔ i ∈ lastIDs f := by
  rw [← representative_iff]
  have := representative_max f i i rfl
  unfold test
  omega

theorem test_width (hu : u ≤ w.hi) (f : Fin u → ℕ) (i : Fin u) :
    bits (test f i) ≤ (w.env 0).width := by
  apply address_word (i := (test f i).natAbs)
  unfold test
  omega

/-- A prefix of the chronological traversal, with the original IDs as witnesses. -/
def kept (f : Fin u → ℕ) (k : ℕ) :=
  ((List.finRange u).take k).filter (StableLast.flagged (lastIDs f))

@[simp] theorem kept_zero (f : Fin u → ℕ) : kept f 0 = [] := by simp [kept]

theorem kept_full (f : Fin u → ℕ) : kept f u = lastIDs f := by
  have full : (List.finRange u).take u = List.finRange u := List.take_of_length_le (by simp)
  rw [kept, full]
  exact (StableLast.inOrder_strict _).eq_of_mem_iff (StableLast.lastIDs_strict _)
    (fun _ => StableLast.mem_inOrder)

theorem kept_step (f : Fin u → ℕ) (hk : k < u) :
    kept f (k+1) = if (⟨k,hk⟩ : Fin u) ∈ lastIDs f then
      kept f k ++ [⟨k,hk⟩] else kept f k := by
  have lt : k < (List.finRange u).length := by simpa using hk
  unfold kept
  rw [Distinct.take_step lt, List.filter_append]
  simp only [List.filter_cons, List.filter_nil, StableLast.flagged_iff, List.getElem_finRange]
  rw [show (Fin.cast List.length_finRange ⟨k,lt⟩ : Fin u) = ⟨k,hk⟩ from rfl]
  split <;> simp

theorem kept_le (f : Fin u → ℕ) (k : ℕ) : (kept f k).length ≤ (lastIDs f).length := by
  have h : (kept f k).Sublist (StableLast.inOrder (lastIDs f)) :=
    (List.take_sublist k (List.finRange u)).filter _
  exact h.length_le.trans_eq (StableLast.inOrder_perm (StableLast.lastIDs_strict f).nodup).length_eq

/-- Each pair is a zero-based offset and a positive count. -/
def descriptor (f : Fin u → ℕ) (i : Fin u) : ℕ × ℕ := (home f i, Slots.multiplicity f (f i))

def descriptors (f : Fin u → ℕ) := (lastIDs f).map (descriptor f)

#print axioms finalOffset
#print axioms representative
#print axioms test
#print axioms descriptors
#print axioms test_pos
#print axioms kept_full

end CVPRelease.GroupOrder
