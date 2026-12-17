import ExactCVP.ReleaseStableLastOrder

/-!
# Writing the reverse permutation and clearing the marks

Both sweeps overwrite register 201's entire array without reading it.
Register 22 survives the sweep, so clearing can follow the distinct scan
without saving its returned count.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.StableLast

variable {w : Window} {u src ids out k b : ℕ} {m : Memory}
variable {ys : List (Fin u)}

/-- Bounds for a single array of capacity u. -/
structure Area (w : Window) (p u : ℕ) : Prop where
  high : 256 < p
  bound : p + u ≤ w.hi

theorem Area.room (h : Area w ids u) : 256 < w.hi :=
  h.high.trans_le ((Nat.le_add_right ..).trans h.bound)

theorem Area.count (h : Area w ids u) : u ≤ w.hi :=
  (Nat.le_add_left ..).trans h.bound

/-- The post-pass reuses the sorted stream for marks and the representative
stream for output. Neither array has any prescribed initial filler. -/
structure Buffers (w : Window) (ids out u : ℕ) : Prop where
  work : Area w ids u
  dest : Area w out u
  sep : apart ids u out u

theorem Buffers.ofLayout (lay : Radix.Layout w src ids u b b)
    (fresh : Distinct.Fresh w src ids out u) : Buffers w ids out u :=
  ⟨⟨lay.destHigh, lay.destEnd⟩, ⟨fresh.high, fresh.bound⟩, fresh.array⟩

/-- Each flag describes membership, including absence. -/
def Flags (ids : ℕ) (ys : List (Fin u)) (m : Memory) : Prop :=
  ∀ i : Fin u, m (ids+i.val) = if i ∈ ys then 1 else 0

def fillOps (rev : Bool) : Ops :=
  if rev then
    [.sub r[24] r[202] r[20], .sub r[24] r[24] r[23],
     .add r[28] r[201] r[20], .store r[28] r[24]]
  else
    [.const r[24] 0, .add r[28] r[201] r[20], .store r[28] r[24]]

def reverseIDs : Text := Radix.sweep (block (fillOps true))
def clear : Text := Radix.sweep (block (fillOps false))

theorem reverseIDs_clean : coinFree (lowered reverseIDs) = true := rfl
theorem clear_clean : coinFree (lowered clear) = true := rfl

theorem fillOps_run (rev : Bool) (a : Area w ids u) (hk : k < u)
    (ptr : m 201 = (ids : ℤ)) (rows : m 202 = (u : ℤ)) (idx : m 20 = (k : ℤ))
    (one : m 23 = 1) :
    Runs w (block (fillOps rev)) m (fillOps rev).length (insert (ids+k) Radix.auxRegs)
      (fun v => v (ids+k) = ((if rev then u-1-k else 0 : ℕ) : ℤ)) := by
  have room := a.room
  have hi := a.bound
  have addr : ((ids : ℤ)+(k : ℤ)).toNat = ids+k := by omega
  have wp : addressBits ids ≤ (w.env 0).width := address_word (by omega)
  have wk : addressBits k ≤ (w.env 0).width := address_word (by omega)
  have wa : bits ((ids : ℤ)+(k : ℤ)) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := ids+k) (by omega)
  have wu : addressBits u ≤ (w.env 0).width := address_word a.count
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have wd : bits ((u : ℤ)-(k : ℤ)) ≤ (w.env 0).width := by
    rw [← Int.natCast_sub hk.le]
    exact address_word (by omega)
  have eq : (u : ℤ) - (k : ℤ) - 1 = ((u-1-k : ℕ) : ℤ) := by omega
  have wv : addressBits (u-1-k) ≤ (w.env 0).width := address_word (by omega)
  apply Runs.block
  · cases rev <;>
      simp [fillOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
        memoryAddresses, operands, Finsupp.update_apply, idx, one, ptr, rows,
        addr, eq, wp, wk, wa, wu, w1, wd, wv, show bits (0 : ℤ) = 0 from rfl] <;> omega
  · cases rev <;>
      simp [fillOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval, Radix.auxRegs,
        Finsupp.update_apply, ptr, idx, addr]
  · cases rev <;>
      simp [fillOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, ptr, idx, addr,
        rows, one, eq]

theorem fill_run (rev : Bool) (a : Area w ids u) (ptr : m 201 = (ids : ℤ))
    (rows : m 202 = (u : ℤ)) :
    Runs w (Radix.sweep (block (fillOps rev))) m
      (3+(u*(((fillOps rev).length+2)+3)+3)) (Distinct.scanWrites ids u)
      (fun v => v 22 = m 22 ∧ ∀ j < u, v (ids+j) = ((if rev then u-1-j else 0 : ℕ) : ℤ)) := by
  let I (k : ℕ) (v : Memory) := v 201 = (ids : ℤ) ∧ v 202 = (u : ℤ) ∧ v 22 = m 22 ∧
    ∀ j < k, v (ids+j) = ((if rev then u-1-j else 0 : ℕ) : ℤ)
  have high := a.high
  have stable : ∀ k {v z}, SameOutside Radix.motion v z → I k v → I k z := by
    rintro k v z fr ⟨base, size, n, words⟩
    have keep (p : ℕ) (h : p = 201 ∨ p = 202 ∨ p = 22 ∨ 256 < p) :=
      fr p (by
        simp only [Radix.motion, Finset.mem_insert, Finset.mem_singleton, show ctl = 256 from rfl]
        omega)
    exact ⟨(keep _ (by decide)).trans base, (keep _ (by decide)).trans size,
      (keep _ (by decide)).trans n, fun j hj => (keep _ (by omega)).trans (words j hj)⟩
  have step : ∀ k, k < u → ∀ v, v 20 = (k : ℤ) → v 23 = 1 → I k v →
      Runs w (block (fillOps rev)) v (fillOps rev).length (Radix.inner ids u) (I (k+1)) := by
    rintro k hk v idx one ⟨base, size, n, words⟩
    refine (fillOps_run rev a hk base size idx one).mono (Radix.slot_inner hk) le_rfl ?_
    intro z fr last
    have keep (p : ℕ) (h : p = 201 ∨ p = 202 ∨ p = 22 ∨ (256 < p ∧ p < ids+k)) :=
      fr p (by simp only [Finset.mem_insert, Radix.auxRegs, mem_rg]; omega)
    refine ⟨(keep _ (by omega)).trans base, (keep _ (by omega)).trans size,
      (keep _ (by omega)).trans n, ?_⟩
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | rfl
    · exact (keep _ (by omega)).trans (words j lt)
    · exact last
  have init : I 0 m := ⟨ptr, rows, rfl, by simp⟩
  exact (Radix.sweep_run I a.room a.count high rows init stable step).result
    (fun _ _ h => h.2.2)

/-- The reverse array is produced physically, with no condition on its old contents. -/
theorem reverseIDs_run (a : Area w ids u) (ptr : m 201 = (ids : ℤ))
    (rows : m 202 = (u : ℤ)) :
    Runs w reverseIDs m (9*u+6) (Distinct.scanWrites ids u)
      (fun v => WordsAt v ids (Radix.encode (backward u))) := by
  refine (fill_run true a ptr rows).mono (Finset.Subset.refl _) ?_ ?_
  · simp [fillOps]; omega
  · intro v _ h
    apply Radix.ids_iff.mp
    intro j hj
    rw [backward_val hj]
    exact h.2 j (by simpa using hj)

/-- The returned representative count in 22 is left intact. -/
theorem clear_run (a : Area w ids u) (ptr : m 201 = (ids : ℤ))
    (rows : m 202 = (u : ℤ)) :
    Runs w clear m (8*u+6) (Distinct.scanWrites ids u)
      (fun v => v 22 = m 22 ∧ Flags ids ([] : List (Fin u)) v) := by
  refine (fill_run false a ptr rows).mono (Finset.Subset.refl _) ?_ ?_
  · simp [fillOps]; omega
  · intro v _ h
    exact ⟨h.1, fun i => by simpa using h.2 i.val i.isLt⟩

end CVPRelease.StableLast
