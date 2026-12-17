import ExactCVP.ReleaseTabAllocateCost

/-!
# The two physical ID streams

The first one records maximal original positions for *all* distinct
coefficient rows. The second stream indexes the surviving rows in the
first stream. Both orders are strictly increasing.
-/

namespace CVPRelease.TabAllocate

open LinftySVP.Algorithm (Memory Program State run addressBits bits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (TableAt RowAt ExactRun)
open TableRows (distinct select score margin)
open TabSelect (Scalars Buffers Represents answer dataWidth digits)

variable {m l u w : ℕ} {D : Bases} {c : Scalars} {s v : Memory}
    {X : IntTable m l} {y : Fin m → ℤ} {xs : List (Coeff l)}
    {A : Basis m l} {t : Fin m → ℚ} {qSq : ℚ}

/-- The index words survive the score and gather passes, even though
register 22 no longer holds the distinct count. -/
def LastAt (s : Memory) (base : ℕ) (xs : List (Coeff l)) : Prop :=
  ∀ j : Fin (distinct xs).length, ∃ i : Fin xs.length,
    s (base+j.val) = (i.val : ℤ) ∧ xs.get i = (distinct xs).get j ∧
      ∀ k, i < k → xs.get i ≠ xs.get k

def positions (xs : List (Coeff l)) :=
  DistinctRows.chosen (DedupPayload.dataWidth xs.get) xs.get

theorem positions_order (xs : List (Coeff l)) :
    (positions xs).map xs.get = distinct xs := by
  simpa only [positions, List.ofFn_get] using
    DistinctRows.chosen_order (DedupPayload.dataWidth_fits xs.get)

theorem positions_length (xs : List (Coeff l)) :
    (positions xs).length = (distinct xs).length := by
  simpa only [List.length_map] using congrArg List.length (positions_order xs)

variable {base : ℕ}

/-- Neither table length nor payload equality alone determines which
occurrence was retained. Maximality fixes the stored word uniquely. -/
theorem LastAt.words (h : LastAt s base xs) : TrimRAM.IDsAt s base (positions xs) := by
  intro j hj
  let a : Fin (distinct xs).length := ⟨j, hj.trans_eq (positions_length xs)⟩
  let i := (positions xs)[j]
  have row : xs.get i = (distinct xs).get a := by
    have eq := positions_order xs
    have hit : ((positions xs).map xs.get)[j]? = (distinct xs)[j]? := by rw [eq]
    rw [List.getElem?_eq_getElem (by simpa using hj), List.getElem?_eq_getElem a.isLt,
      List.getElem_map] at hit
    exact Option.some.inj hit
  obtain ⟨k, word, same, last⟩ := h a
  have right : ∀ d, i < d → xs.get i ≠ xs.get d := by
    intro d lt equal
    have mem : i ∈ positions xs := List.getElem_mem hj
    exact (StableLast.mem_lastIDs _ _).mp mem d lt
      ((PackRows.keys_eq_iff (DedupPayload.dataWidth_fits xs.get) i d).mpr equal)
  have eq : k = i := le_antisymm
    (le_of_not_gt fun gt => right k gt (row.trans same.symm))
    (le_of_not_gt fun gt => last i gt (same.trans row.symm))
  exact word.trans (congrArg (fun x : Fin xs.length => (x.val : ℤ)) eq)

theorem LastAt.increasing (h : LastAt s base xs)
    (a b : Fin (distinct xs).length) (lt : a < b) :
    s (base+a.val) < s (base+b.val) := by
  have len := positions_length xs
  have ha : a.val < (positions xs).length := a.isLt.trans_eq len.symm
  have hb : b.val < (positions xs).length := b.isLt.trans_eq len.symm
  rw [h.words _ ha, h.words _ hb]
  have order : (positions xs).Pairwise (· < ·) := StableLast.lastIDs_strict _
  exact Int.ofNat_lt.mpr (List.pairwise_iff_get.mp order ⟨_, ha⟩ ⟨_, hb⟩ lt)

/-- Read a retained original row number through the two physical ID arrays. -/
def origin (F u : ℕ) (s : ℕ → ℤ) (j : ℕ) : ℤ :=
  s (F+u+u+(s (F+u+j)).toNat)

structure Selected (D : Bases) (c : Scalars) (X : IntTable m l) (y : Fin m → ℤ)
    (A : Basis m l) (t : Fin m → ℚ) (qSq : ℚ) (xs : List (Coeff l)) (s : Memory) : Prop where
  result : TabSelect.Result (buffers D xs.length l) c X y A t qSq xs s
  last : LastAt s (D.free+xs.length+xs.length) xs
  origins : TabSelect.Origins (buffers D xs.length l) xs (answer c A t qSq xs) s

theorem Selected.stable (h : Selected D c X y A t qSq xs s)
    (i j : Fin (answer c A t qSq xs).length) (lt : i < j) :
    origin D.free xs.length s i.val < origin D.free xs.length s j.val := by
  obtain ⟨a, _, first, _⟩ := h.origins i
  obtain ⟨b, _, second, _⟩ := h.origins j
  have trim := h.result.physical.index
  have bound : a < b := by
    let d := TabSelect.params (buffers D xs.length l) c xs.length
    let f := ScoreRAM.scores X y (distinct xs).get
    have len : (TrimRAM.selected d f).length = (answer c A t qSq xs).length :=
      Int.ofNat_inj.mp (trim.count.symm.trans h.result.length)
    have hi := i.isLt.trans_eq len.symm
    have hj := j.isLt.trans_eq len.symm
    have ord := List.pairwise_iff_get.mp (TrimRAM.chronological d f) ⟨_, hi⟩ ⟨_, hj⟩
      (show (⟨i.val, hi⟩ : Fin (TrimRAM.selected d f).length) < ⟨j.val, hj⟩ from lt)
    have one : a.val = (TrimRAM.selected d f)[i.val].val :=
      Int.ofNat_inj.mp (first.symm.trans (trim.ids _ hi))
    have two : b.val = (TrimRAM.selected d f)[j.val].val :=
      Int.ofNat_inj.mp (second.symm.trans (trim.ids _ hj))
    change a.val < b.val
    rw [one, two]
    exact ord
  simp only [buffers] at first second
  rw [origin, origin, first, second, Int.toNat_natCast, Int.toNat_natCast]
  exact h.last.increasing a b bound

theorem Selected.source (h : Selected D c X y A t qSq xs s)
    (j : Fin (answer c A t qSq xs).length) :
    ∃ i : Fin xs.length, origin D.free xs.length s j.val = (i.val : ℤ) ∧
      xs.get i = (answer c A t qSq xs).get j ∧
      (∀ k, xs.get k = xs.get i → k ≤ i) ∧
      ∀ d : Fin l, s (output D.free xs.length l+j.val*l+d.val) = xs.get i d := by
  obtain ⟨a, i, slot, id, _, row, last, cells⟩ := h.origins j
  simp only [buffers] at slot id
  exact ⟨i, by rw [origin, slot, Int.toNat_natCast, id], row,
    fun k eq => last k (eq.trans row), cells⟩

#print axioms positions
#print axioms origin
#print axioms LastAt.words
#print axioms LastAt.increasing
#print axioms Selected.stable
#print axioms Selected.source

end CVPRelease.TabAllocate
