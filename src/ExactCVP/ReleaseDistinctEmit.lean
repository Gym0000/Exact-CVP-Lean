import ExactCVP.ReleaseDistinctCode

/-! The store uses the next free slot. The positive branch clears its own guard. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Distinct

variable {w : Window} {u src ids out k : ℕ} {f : Fin u → ℕ} {m s : Memory}
variable {xs ys : List (Fin u)} {p : Option ℕ} {i : Fin u}

def storeWrites (a : ℕ) : Finset ℕ := {a, 28, 22, 27}

theorem store_inner (hk : k < u) : storeWrites (out+k) ⊆ Radix.inner out u := by
  simp [storeWrites, Finset.insert_subset_iff, Radix.inner, Radix.auxRegs, hk]

theorem emit_run (lay : Layout w src ids out f) (dest : m 204 = (out : ℤ))
    (hk : k < u) (count : m 22 = (k : ℤ)) (id : m 24 = (i.val : ℤ)) (unit : m 23 = 1) :
    Runs w (block emitOps) m 4 (storeWrites (out+k))
      (fun v => v (out+k) = (i.val : ℤ) ∧ v 22 = ((k+1 : ℕ) : ℤ) ∧ v 27 = 0) := by
  have room := lay.room
  have lo := lay.high
  have hi := lay.bound
  have ptr : ((out : ℤ)+(k : ℤ)).toNat = out+k := by omega
  have ne (a : ℕ) (ha : a ≤ 256) : out+k ≠ a := by omega
  have ne' (a : ℕ) (ha : a ≤ 256) : a ≠ out+k := by omega
  have wo : addressBits out ≤ (w.env 0).width := address_word (by omega)
  have wk : addressBits k ≤ (w.env 0).width := address_word (by omega)
  have wi : addressBits i.val ≤ (w.env 0).width := address_word (by omega)
  have wa : bits ((out : ℤ)+(k : ℤ)) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := out+k) (by omega)
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  apply Runs.block
  · simp [emitOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, dest, count, id, unit, ptr, ne',
      wo, wk, wi, wa, w1, show bits (0 : ℤ) = 0 from rfl]
    omega
  · simp [emitOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval, Finsupp.update_apply,
      dest, count, ptr, storeWrites]
  · simp [emitOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, dest,
      count, id, unit, ptr, ne, ne']

/-- A positive difference, of any allowed magnitude, executes exactly one
copy. Both paths pay for a final test and the two-instruction exit. -/
theorem guarded_run {post : Memory → Prop} {E : Finset ℕ}
    (room : 256 < w.hi) (ctrl : ctl ∈ E) (width : bits (m 27) ≤ (w.env 0).width)
    (stable : ∀ v, post v → post (v.update ctl 1))
    (off : ¬0 < m 27 → post m)
    (on : 0 < m 27 → Runs w (block emitOps) m 4 E (fun v => post v ∧ v 27 = 0)) :
    Runs w (.whilePos r[27] (block emitOps)) m 10 E post := by
  by_cases pos : 0 < m 27
  · obtain ⟨v, k, path, hk, ⟨hv, zero⟩, fr, pre⟩ := on pos
    have yes : 0 < m (r[27] : Fin 256).val := pos
    have hz : v.update ctl 1 (r[27] : Fin 256).val = 0 := by
      simp [Finsupp.update_apply, show ctl = 256 from rfl, zero]
    have no := not_lt.mpr (le_of_eq hz)
    have small : bits (v.update ctl 1 (r[27] : Fin 256).val) ≤ (w.env 0).width := by
      rw [hz]
      exact Nat.zero_le _
    exact ⟨_, 1+k+2+3, Steps.whileMore yes room width path (Steps.whileDone no room small),
      by omega, stable _ (stable _ hv), (fr.update ctrl 1).update ctrl 1,
      prefixIn_whileMore yes ctrl path pre (prefixIn_whileDone no ctrl)⟩
  · have no : ¬0 < m (r[27] : Fin 256).val := pos
    exact ⟨_, 3, Steps.whileDone no room width, by decide, stable _ (off pos),
      (SameOutside.refl E m).update ctrl 1, prefixIn_whileDone no ctrl⟩

end CVPRelease.Distinct
