import ExactCVP.ReleaseAuxFinishCaller

/-! Concrete states at the completed-loop boundary. Only the controller,
its row cells and the five header fields are overlaid on the old memory.
These test data do not form part of the machine text. -/

namespace CVPRelease.AuxFinish

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt RowAt)
open Spec (Basis Coeff)
open ForestLoop (Batch cursor)

namespace Test

noncomputable def overlay (s : Memory) (p : ℕ) : List ℤ → Memory
  | [] => s
  | x::xs => (overlay s (p+1) xs).update p x

theorem outside (s : Memory) (p : ℕ) (xs : List ℤ) (q : ℕ)
    (h : q < p ∨ p+xs.length ≤ q) : overlay s p xs q = s q := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at h
    simp only [overlay,Finsupp.update_apply,ite_eq_right (show q ≠ p by omega)]
    exact ih _ (by omega)

theorem overlaid (s : Memory) (p : ℕ) (xs : List ℤ) : WordsAt (overlay s p xs) p xs := by
  induction xs generalizing p with
  | nil => exact wordsAt_nil _ _
  | cons x xs ih =>
    rw [wordsAt_cons,overlay]
    refine ⟨by simp,?_⟩
    intro j
    exact (show ((overlay s (p+1) xs).update p x) (p+1+j.val) =
      overlay s (p+1) xs (p+1+j.val) by simp [Finsupp.update_apply,show p+1+j.val ≠ p by omega]).trans
        (ih (p+1) j)

noncomputable def header (t : Batch) (G count : ℕ) (s : Memory) :=
  let a := (((s.update 100 t.d).update 101 t.r).update 102 t.j).update 103 t.k
  let b := ((a.update 113 G).update 116 t.cap).update 117 count
  (b.update 118 t.base).update 119 0

theorem header_kept (t : Batch) (G count : ℕ) (s : Memory) (q : ℕ) (h : 119 < q) :
    header t G count s q = s q := by
  have ne (j : ℕ) (le : j ≤ 119) : q ≠ j := by omega
  simp [header,Finsupp.update_apply,ne]

noncomputable def state (t : Batch) (old : Memory) (xs : List t.Row) (G pc time peak : ℕ) : State :=
  ⟨pc,header t G xs.length (overlay old t.base (cw xs)),false,time,peak⟩

theorem state_cursor (t : Batch) (old : Memory) (xs : List t.Row) (G pc time peak : ℕ) :
    cursor (state t old xs G pc time peak) = G := by
  simp [cursor,state,header,Finsupp.update_apply]

theorem ready {t : Batch} {old : Memory} {G step : ℕ} {xs : List t.Row}
    (high : 265 ≤ t.base) (count : xs.length ≤ t.slots)
    (lo : t.start ≤ G) (hi : G ≤ t.last step) (tail : Guest.Clean G old) (pc time peak : ℕ) :
    ForestLoop.Ready t old step 0 xs (state t old xs G pc time peak) := by
  let a := state t old xs G pc time peak
  have eq := state_cursor t old xs G pc time peak
  have preserve (q : ℕ) (l : 119 < q) (u : q < t.base) : a.mem q = old q :=
    (header_kept _ _ _ _ q l).trans (outside _ _ _ _ (.inl u))
  have room : t.base + (cw xs).length ≤ G := by
    rw [AppendRoots.cw_size]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _).trans lo
  have cells : WordsAt a.mem t.base (cw xs) := fun j =>
    (header_kept _ _ _ _ _ (by omega)).trans (overlaid old t.base (cw xs) j)
  refine ⟨rfl,high,?_,?_,⟨fun q l u => preserve _ (by omega) (by omega),
    fun q l u => preserve _ (by omega) u⟩,?_,Nat.zero_le _,?_,eq.symm ▸ lo,?_⟩
  · rw [eq]
    constructor <;> simp [state,header,Finsupp.update_apply]
  · refine ⟨by omega,?_,?_,?_,cells⟩ <;> simp [state,header,Finsupp.update_apply]
  · rw [eq]
    intro q hq
    exact (header_kept _ _ _ _ _ (by omega)).trans
      ((outside _ _ _ _ (.inr (room.trans hq))).trans (tail q hq))
  · simpa using count
  · rw [eq,Nat.sub_zero]; exact hi

theorem site (f : ℕ → Program) (front back : Program) :
    At (front ++ (f front.length ++ back)) front.length (f front.length) := by
  simpa only [Nat.zero_add] using (At.self (front ++ (f front.length ++ back))).right.left

theorem dirty_tail {m l i F G : ℕ} {D : Problem m l} {s : Memory}
    (input : Input D F i s) (le : F+8 ≤ G) (tail : Guest.Clean G s) :
    Guest.Clean G (prepared s) :=
  fun q hi => ((init_exact input).2.above q (le.trans hi)).trans (tail q hi)

#print axioms ready
end Test
end CVPRelease.AuxFinish
