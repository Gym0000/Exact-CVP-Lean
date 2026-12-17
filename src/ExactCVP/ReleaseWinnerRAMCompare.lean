import ExactCVP.ReleaseWinnerRAMStamp

namespace CVPRelease.WinnerRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount,
  addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

variable {W : Window} {B : Bases} {u K w k n a : ℕ}
variable {key : Fin u → ℕ} {score : Fin u → ℤ} {i : Fin u}
variable {m v z : Mem}

open Winners (Cell revise scan)
variable {c : Option (Cell u)}

/-! # Conditional signed comparison and coherent writes of the winning pair -/

def cmpWrites : Finset ℕ := {27,29,30,256}
def pairWrites (B : Bases) (k : ℕ) : Finset ℕ := {29,30,256,B.winner+k,B.best+k}

theorem compare_run (lay : Layout W B u K) (fit : Fits K w key score) (hw : w ≤ W.width)
    (base : m 215 = (B.best : ℤ)) (word : m 24 = (key i : ℤ))
    (cur : m 25 = score i) (d : Cell u) (old : m (B.best+key i) = score d.winner) :
    Costed W (block compareOps) m 4 cmpWrites
      (fun z => z 29 = score d.winner - score i ∧ z 27 = 0) := by
  have high := lay.best.high
  have bound := lay.best.bound
  have hk := fit.keyLt i
  have ptr : ((B.best : ℤ)+key i).toNat = B.best+key i := by omega
  have ne : B.best+key i ≠ 30 := by omega
  have wp : addrBits B.best ≤ (W.env 0).width := address_word (by omega)
  have wk : addrBits (key i) ≤ (W.env 0).width := address_word (by omega)
  have wa := addr_add (W := W) (p := B.best) (j := key i) (by omega)
  refine Costed.block _ ?_ ?_ ?_ rfl
  · simp [compareOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, memoryAddresses,
      operands, Finsupp.update_apply, base, word, cur, ptr, ne, old, wp, wk, wa,
      fit.score_word hw i, fit.score_word hw d.winner, show bitCount (0 : ℤ) = 0 from rfl]
    omega
  · simp [compareOps, writesIn, Named.Op.lower, opWrite, cmpWrites]
  · simp [compareOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, base,
      word, cur, ptr, ne, old]

/-- When the stamp is zero this branch performs no indirect read. -/
theorem compareOld_run (lay : Layout W B u K) (fit : Fits K w key score) (hw : w ≤ W.width)
    (base : m 215 = (B.best : ℤ)) (word : m 24 = (key i : ℤ))
    (cur : m 25 = score i) (seen : m 27 = stamp c) (flag : m 29 = 1)
    (pair : PairAt B score (key i) m c) :
    Costed W compareOld m 10 cmpWrites (fun z => z 29 = diff score i c) := by
  have width : bitCount (m 27) ≤ (W.env 0).width := seen.symm ▸ stamp_bits lay.keys.count c
  apply once (r := r[27]) (t := 4) lay.keys.room (by simp [cmpWrites, show ctl = 256 from rfl]) width
  · intro v hv
    simpa [Finsupp.update_apply, show ctl = 256 from rfl] using hv
  · change ¬0 < m 27 → _
    rw [seen]
    cases c with
    | none => exact fun _ => flag
    | some d => simp [stamp]
  · change 0 < m 27 → _
    rw [seen]
    cases c with
    | none => simp [stamp]
    | some d => exact fun _ => compare_run lay fit hw base word cur d pair.2

theorem replace_run (lay : Layout W B u K) (fit : Fits K w key score) (hw : w ≤ W.width)
    (win : m 214 = (B.winner : ℤ)) (best : m 215 = (B.best : ℤ))
    (idx : m 20 = (i.val : ℤ)) (word : m 24 = (key i : ℤ)) (cur : m 25 = score i) :
    Costed W (block replaceOps) m 5 (pairWrites B (key i)) (fun z =>
      z (B.winner+key i) = (i.val : ℤ) ∧ z (B.best+key i) = score i ∧ z 29 = 0) := by
  have wh := lay.winner.high
  have bh := lay.best.high
  have we := lay.winner.bound
  have be := lay.best.bound
  have hu := lay.keys.count
  have hk := fit.keyLt i
  have sep := lay.wb
  unfold apart at sep
  have wp : ((B.winner : ℤ)+key i).toNat = B.winner+key i := by omega
  have bp : ((B.best : ℤ)+key i).toNat = B.best+key i := by omega
  have nw (a : ℕ) (ha : a ≤ 256) : a ≠ B.winner+key i := by omega
  have wn (a : ℕ) (ha : a ≤ 256) : B.winner+key i ≠ a := by omega
  have bn (a : ℕ) (ha : a ≤ 256) : B.best+key i ≠ a := by omega
  have ne : B.winner ≠ B.best := by omega
  have ww : addrBits B.winner ≤ (W.env 0).width := address_word (by omega)
  have wb : addrBits B.best ≤ (W.env 0).width := address_word (by omega)
  have wk : addrBits (key i) ≤ (W.env 0).width := address_word (by omega)
  have wi : addrBits i.val ≤ (W.env 0).width := address_word (by omega)
  have wa := addr_add (W := W) (p := B.winner) (j := key i) (by omega)
  have wd := addr_add (W := W) (p := B.best) (j := key i) (by omega)
  refine Costed.block _ ?_ ?_ ?_ rfl
  · simp [replaceOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, memoryAddresses,
      operands, Finsupp.update_apply, win, best, idx, word, cur, wp, bp, nw, ww, wb, wk,
      wi, wa, wd, fit.score_word hw i, show bitCount (0 : ℤ) = 0 from rfl]
    omega
  · simp [replaceOps, writesIn, Named.Op.lower, opWrite, evalOp, Finsupp.update_apply,
      win, best, word, wp, bp, nw, pairWrites]
  · simp [replaceOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, win, best,
      idx, word, cur, wp, bp, nw, wn, bn, ne]

/-- Strict positivity of old minus new preserves the first minimum on ties. -/
theorem replaceBest_run (lay : Layout W B u K) (fit : Fits K w key score) (hw : w ≤ W.width)
    (win : m 214 = (B.winner : ℤ)) (best : m 215 = (B.best : ℤ))
    (idx : m 20 = (i.val : ℤ)) (word : m 24 = (key i : ℤ)) (cur : m 25 = score i)
    (flag : m 29 = diff score i c) (pair : PairAt B score (key i) m c) :
    Costed W replaceBest m 11 (pairWrites B (key i))
      (fun z => PairAt B score (key i) z (some (revise score i c))) := by
  have width : bitCount (m 29) ≤ (W.env 0).width := by
    rw [flag]
    exact (diff_bits fit i c).trans (payload hw)
  apply once (r := r[29]) (t := 5) lay.keys.room (by simp [pairWrites, show ctl = 256 from rfl]) width
  · intro v hv
    have wh := lay.winner.high
    have bh := lay.best.high
    apply hv.keep <;> simp only [Finsupp.update_apply, show ctl = 256 from rfl] <;>
      rw [ite_eq_right (by omega)]
  · change ¬0 < m 29 → _
    rw [flag]
    exact fun off => revise_off off pair
  · change 0 < m 29 → _
    rw [flag]
    intro on
    apply (replace_run lay fit hw win best idx word cur).result
    rintro v _ ⟨id, value, zero⟩
    exact ⟨revise_on on id value, zero⟩

#print axioms compareOld_run
#print axioms replaceBest_run

end CVPRelease.WinnerRAM
