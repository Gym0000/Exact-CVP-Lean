import ExactCVP.ReleaseTinyChooseTrace

/-! # Exact store and reload ticks in arbitrary surrounding code -/

namespace CVPRelease.TinyChoose

open LinftySVP.Algorithm.Structured
open RSA.RAM.Lib
open Split (IntTable)
open Chunks (indirect)
open ScoreRAM (scores tableTicks storeTick)
open ShortestRAM (nextID)

variable {m n k p q a out : ℕ} {X : IntTable m n} {y : Fin m → ℤ} {Z : IntTable k n}
  {P : LinftySVP.Algorithm.Program} {x : LinftySVP.Algorithm.State}

/-- Offset within the minimum scan. The first word initializes the
incumbent. Subsequent words are loaded after a test and two direct ops. -/
def loadTick (i : ℕ) := if i = 0 then 2 else 4 + ((i-1)*(8+3)+1+2)

theorem min_slot (out : ℕ) (pos : 0 < k) (f : Fin k → ℤ) (i : Fin k) :
    (minLog out pos f)[loadTick i.val]? = some (some (.read (out+i.val) (f i))) := by
  by_cases zero : i.val = 0
  · rw [show i = ⟨0,pos⟩ from Fin.ext zero]
    rfl
  let j : Fin (k-1) := ⟨i.val-1, by omega⟩
  have slot := ScoreRAM.loop_tick (f := compareLog out f) (c := 8) (a := 2)
    (fun _ => rfl) (by decide) (k-1) le_rfl j
  have eq : nextID (j.rev.castLE (le_refl (k-1))) = i := by
    apply Fin.ext
    simp [nextID, Fin.rev, j]
    omega
  rw [minLog, loadTick, ite_eq_right zero, List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
  rw [slot, compareLog, eq]
  rfl

theorem store_slot (p q a out : ℕ) (X : IntTable m n) (y : Fin m → ℤ)
    (Z : IntTable k n) (pos : 0 < k) (i : Fin k) :
    (accessLog p q a out X y Z pos)[5 + storeTick m n i.val]? =
      some (some (.write (out+i.val) (scores X y Z i))) := by
  have small := ScoreRAM.storeTick_lt m n i
  rw [accessLog, List.getElem?_append_left (by
    rw [List.length_append, List.length_append, table_length]
    simp only [List.length_cons, List.length_nil]
    omega), List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by rw [table_length]; exact small), ScoreRAM.tableLog_slot]

theorem load_slot (p q a out : ℕ) (X : IntTable m n) (y : Fin m → ℤ)
    (Z : IntTable k n) (pos : 0 < k) (i : Fin k) :
    (accessLog p q a out X y Z pos)[5 + (tableTicks k m n + loadTick i.val)]? =
      some (some (.read (out+i.val) (scores X y Z i))) := by
  have small := (List.getElem?_eq_some_iff.mp (min_slot out pos (scores X y Z) i)).choose
  rw [accessLog, List.getElem?_append_left (by
    rw [List.length_append, List.length_append, table_length]
    simp only [List.length_cons, List.length_nil]
    omega), List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_right (by rw [table_length]; omega), table_length,
    Nat.add_sub_cancel_left, min_slot]

/-- The loads refer to scores stored earlier in this very call. No
assumption about the destination or any previous selection is needed. -/
theorem cache_at (pos : 0 < k) (l : Layout p q a out m n k) (h : Handoff p q a out X y Z x.mem)
    (live : x.halted = false) (code : At P x.pc (program x.pc)) (i : Fin k) :
    let put := 5 + storeTick m n i.val
    let get := 5 + (tableTicks k m n + loadTick i.val)
    put < get ∧ get < ticks m n k ∧
    (∀ z ∈ (LinftySVP.Algorithm.run P put x).support,
      indirect z.mem P[z.pc]? = some (.write (out+i.val) (scores X y Z i))) ∧
    (∀ z ∈ (LinftySVP.Algorithm.run P get x).support,
      indirect z.mem P[z.pc]? = some (.read (out+i.val) (scores X y Z i))) := by
  intro put get
  have obs := observed (W := arena x.mem p q a out m n k) pos l le_rfl h le_rfl
    (ScoreRAM.window_fits ..) P x rfl live code
  have hit {j : ℕ} {op : Chunks.Access}
      (slot : (accessLog p q a out X y Z pos)[j]? = some (some op)) :
      j < ticks m n k ∧ ∀ z ∈ (LinftySVP.Algorithm.run P j x).support,
        indirect z.mem P[z.pc]? = some op := by
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp slot
    exact ⟨lt.trans_eq (access_length ..), fun z hz => (obs j lt z hz).trans eq⟩
  refine ⟨?_, (hit (load_slot _ _ _ _ _ _ _ _ i)).1,
    (hit (store_slot _ _ _ _ _ _ _ _ i)).2, (hit (load_slot _ _ _ _ _ _ _ _ i)).2⟩
  exact Nat.add_lt_add_left ((ScoreRAM.storeTick_lt m n i).trans_le (Nat.le_add_right ..)) _

#print axioms loadTick
#print axioms min_slot
#print axioms store_slot
#print axioms load_slot
#print axioms cache_at

end CVPRelease.TinyChoose
