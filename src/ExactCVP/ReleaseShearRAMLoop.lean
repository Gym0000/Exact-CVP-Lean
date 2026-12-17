import ExactCVP.ReleaseShearRAMStore

/-! # Iterate over all coefficients in increasing address order -/

namespace CVPRelease.ShearRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open CenterRAM (slot)
variable {n w : ℕ} {W : Window} {p : Pointers} {x : Row n} {m u : Memory}

structure Cursor (p : Pointers) (x : Row n) (j k : ℕ) (m : Memory) : Prop where
  live : Live p x m
  ptr : m 61 = (slot p.dst j : ℤ)
  col : m 62 = (j : ℤ)
  left : m 63 = (k : ℤ)
  filled : Filled p x j m

theorem Cursor.keep {j k : ℕ} (d : Cursor p x j k m) (b : Layout W n p)
    (fr : SameOutside (bankSet 60) m u) : Cursor p x j k u := by
  have := b.dst
  exact ⟨d.live.keep b fr, (fr _ (by simp)).trans d.ptr, (fr _ (by simp)).trans d.col,
    (fr _ (by simp)).trans d.left,
    d.filled.frame (fun a lo _ => fr _ (by rw [mem_bankSet]; omega))⟩

theorem advance_run {j k : ℕ} (b : Layout W n p) (d : Live p x m)
    (le : j+k+1 = n) (col : m 62 = (j : ℤ)) (left : m 63 = ((k+1 : ℕ) : ℤ))
    (ptr : m 61 = (slot p.dst (j+1) : ℤ)) (done : Filled p x (j+1) m) :
    Runs W (block advanceOps) m 2 (bankSet 70) (Cursor p x (j+1) k) := by
  have wr : writesIn (rg 62 2) advanceOps m := by
    simp [advanceOps, writesIn, writeAddress, Named.Op.lower]
  have fr := evalBlock_frame wr
  have sub : rg 62 2 ⊆ bankSet 70 := by
    intro a ha
    rw [mem_rg] at ha
    rw [mem_bankSet]
    omega
  have step : Runs W (block advanceOps) m 2 (rg 62 2) (Cursor p x (j+1) k) := by
    have high := b.dst
    have live : Live p x (evalBlock advanceOps m) :=
      ⟨d.toActive.keep b le_rfl (fr.mono sub), (fr _ (by simp)).trans d.den,
        (fr _ (by simp)).trans d.one, (fr _ (by simp)).trans d.zero⟩
    refine Runs.block advanceOps ?_ wr ⟨live,(fr _ (by simp)).trans ptr,?_,?_,
      done.frame (fun a lo _ => fr _ (by rw [mem_rg]; omega))⟩
    · have room := b.room
      have len := b.len
      have wc := address_word (w := W) (show j ≤ W.hi by omega)
      have wl := address_word (w := W) (show k+1 ≤ W.hi by omega)
      have one : 1 ≤ (W.env 0).width := by simp [Window.env]
      simp at wc wl
      simp [advanceOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
        operands, Finsupp.update_apply, col, left, d.one]
      omega
    all_goals simp [advanceOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      col, left, d.one]
  exact step.mono sub le_rfl (fun _ _ h => h)

theorem column_round (b : Bounds W p x w) (j : Fin n) {k : ℕ}
    (len : j.val+k+1 = n) (c : Cursor p x j.val (k+1) m) :
    Runs W columnBody m (bodyTicks n w) (footprint 70 p.dst (rowLen n))
      (Cursor p x (j.val+1) k) := by
  have high := b.layout.dst
  have lo : p.dst ≤ slot p.dst j.val := by unfold slot; omega
  have hi : slot p.dst j.val + 2 ≤ p.dst + rowLen n := by unfold slot rowLen; omega
  unfold columnBody bodyTicks
  refine thenRun (coefficient_run b c.live j c.col) (bank_sub (by decide)) ?_
  intro u f out
  have saved := c.keep b.layout f
  refine thenRun (put_run (high.trans_le lo) (hi.trans b.layout.top) b.word saved.ptr
    saved.live.one out) (put_sub lo hi) ?_
  intro v g pair
  have live := put_keeps saved.live b.layout lo hi g
  have col := (g 62 (by rw [mem_put]; omega)).trans saved.col
  have left := (g 63 (by rw [mem_put]; omega)).trans saved.left
  have ptr : v 61 = (slot p.dst (j.val+1) : ℤ) := by rw [pair.2]; unfold slot; omega
  exact (advance_run b.layout live len col left ptr (saved.filled.next j high g pair.1)).mono
    (bank_sub le_rfl) le_rfl (fun _ _ h => h)

theorem columns_final (b : Bounds W p x w) (c : Cursor p x 0 n m) :
    Runs W columns m (n * (bodyTicks n w + 3) + 3) (footprint 70 p.dst (rowLen n))
      (Cursor p x n 0) := by
  let I := fun k => Cursor p x (n-k) k
  have init : I n m := by simpa [I] using c
  have loop : Runs W columns m (n * (bodyTicks n w + 3) + 3)
      (footprint 70 p.dst (rowLen n)) (I 0) := by
    apply Runs.countdown (r := r[63]) (body := columnBody) b.layout.room
      (bank_sub le_rfl (control 70)) b.layout.len init
    · exact fun _ _ h => h.left
    · intro k u h
      exact h.keep b.layout ((SameOutside.update_singleton u ctl 1).mono
        (Finset.singleton_subset_iff.mpr (control 60)))
    · intro k u hk h
      let j : Fin n := ⟨n-(k+1), by omega⟩
      have e : n-k = j.val+1 := by dsimp [j]; omega
      dsimp only [I]
      rw [e]
      exact column_round b j (by dsimp [j]; omega) h
  exact loop

theorem columns_run (b : Bounds W p x w) (c : Cursor p x 0 n m) :
    Runs W columns m (n * (bodyTicks n w + 3) + 3) (footprint 70 p.dst (rowLen n))
      (fun u => WordsAt u p.dst x.words) :=
  (columns_final b c).result fun _ _ h => h.filled.words

#print axioms column_round
#print axioms columns_run
end CVPRelease.ShearRAM
