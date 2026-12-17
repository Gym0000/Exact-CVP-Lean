import ExactCVP.ReleaseWinnerRAMClear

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

/-! # A physical representation of each observed key

A zero stamp is the entire representation of absence. The pair of
winner and best score is required only for a previously visited key.
-/

def stamp : Option (Cell u) → ℤ
  | none => 0
  | some d => (d.last.val : ℤ) + 1

def PairAt (B : Bases) (score : Fin u → ℤ) (k : ℕ) (m : Mem) : Option (Cell u) → Prop
  | none => True
  | some d => m (B.winner+k) = (d.winner.val : ℤ) ∧ m (B.best+k) = score d.winner

structure Resident (B : Bases) (score : Fin u → ℤ) (k : ℕ) (c : Option (Cell u)) (m : Mem) :
    Prop where
  last : m (B.last+k) = stamp c
  pair : PairAt B score k m c

/-- The replacement guard after the optional comparison. -/
def diff (score : Fin u → ℤ) (i : Fin u) : Option (Cell u) → ℤ
  | none => 1
  | some d => score d.winner - score i

theorem stamp_bits (hu : u ≤ W.hi) (c : Option (Cell u)) :
    bitCount (stamp c) ≤ (W.env 0).width := by
  cases c with
  | none => exact Nat.zero_le _
  | some d =>
    change bitCount ((d.last.val : ℤ)+1) ≤ _
    rw [← Int.natCast_succ]
    exact address_word (d.last.isLt.trans_le hu)

theorem payload (hw : w ≤ W.width) : w+1 ≤ (W.env 0).width := by
  simp only [Window.env]
  omega

theorem Fits.score_word (fit : Fits K w key score) (hw : w ≤ W.width) (i : Fin u) :
    bitCount (score i) ≤ (W.env 0).width :=
  (fit.width i).trans ((Nat.le_succ _).trans (payload hw))

theorem diff_bits (fit : Fits K w key score) (i : Fin u) (c : Option (Cell u)) :
    bitCount (diff score i c) ≤ w+1 := by
  cases c with
  | none => simpa only [diff, show bitCount (1 : ℤ) = 1 by decide] using Nat.succ_le_succ (Nat.zero_le w)
  | some d => exact bits_sub_bound _ _ (fit.width d.winner) (fit.width i)

theorem PairAt.keep (h : PairAt B score k m c)
    (win : v (B.winner+k) = m (B.winner+k)) (best : v (B.best+k) = m (B.best+k)) :
    PairAt B score k v c := by
  cases c with
  | none => trivial
  | some d => exact ⟨win.trans h.1, best.trans h.2⟩

theorem Resident.keep (h : Resident B score k c m)
    (last : v (B.last+k) = m (B.last+k))
    (win : v (B.winner+k) = m (B.winner+k)) (best : v (B.best+k) = m (B.best+k)) :
    Resident B score k c v :=
  ⟨last.trans h.last, h.pair.keep win best⟩

theorem revise_stamp (score : Fin u → ℤ) (i : Fin u) (c : Option (Cell u)) :
    stamp (some (revise score i c)) = (i.val : ℤ)+1 := by
  cases c <;> rfl

theorem revise_on (pos : 0 < diff score i c)
    (win : m (B.winner+k) = (i.val : ℤ)) (best : m (B.best+k) = score i) :
    PairAt B score k m (some (revise score i c)) := by
  cases c with
  | none => exact ⟨win, best⟩
  | some d =>
    have lt : score i < score d.winner := sub_pos.mp pos
    simpa only [revise, PairAt, ite_eq_left lt] using And.intro win best

theorem revise_off (off : ¬0 < diff score i c) (h : PairAt B score k m c) :
    PairAt B score k m (some (revise score i c)) := by
  cases c with
  | none => exact (off (show (0 : ℤ) < 1 by decide)).elim
  | some d =>
    have le : ¬score i < score d.winner := mt sub_pos.mpr off
    simpa only [revise, PairAt, ite_eq_right le] using h

def stampWrites (B : Bases) (k : ℕ) := insert (B.last+k) (rg 25 5)

/-- Fetch the signed input, remember the old stamp and install the new one.
The old stamp is read before the write even at repeated offsets. -/
theorem stamp_run (lay : Layout W B u K) (fit : Fits K w key score) (hw : w ≤ W.width)
    (h : Input B key score m) (idx : m 20 = (i.val : ℤ)) (one : m 23 = 1)
    (word : m 24 = (key i : ℤ)) (old : m (B.last+key i) = stamp c) :
    Costed W (block stampOps) m 7 (stampWrites B (key i)) (fun z =>
      z 25 = score i ∧ z 27 = stamp c ∧ z 29 = 1 ∧ z (B.last+key i) = (i.val : ℤ)+1) := by
  have sh := lay.scores.high
  have lh := lay.last.high
  have sb := lay.scores.bound
  have lb := lay.last.bound
  have hk := fit.keyLt i
  have sp : ((B.scores : ℤ)+i.val).toNat = B.scores+i.val := by omega
  have lp : ((B.last : ℤ)+key i).toNat = B.last+key i := by omega
  have sn (a : ℕ) (ha : a ≤ 256) : B.scores+i.val ≠ a := by omega
  have ln (a : ℕ) (ha : a ≤ 256) : B.last+key i ≠ a := by omega
  have nl (a : ℕ) (ha : a ≤ 256) : a ≠ B.last+key i := by omega
  have ws : addrBits B.scores ≤ (W.env 0).width := address_word (by omega)
  have wl : addrBits B.last ≤ (W.env 0).width := address_word (by omega)
  have wi : addrBits i.val ≤ (W.env 0).width := address_word (by omega)
  have wk : addrBits (key i) ≤ (W.env 0).width := address_word (by omega)
  have wa := addr_add (W := W) (p := B.scores) (j := i.val) (by omega)
  have wb := addr_add (W := W) (p := B.last) (j := key i) (by omega)
  have wo := stamp_bits lay.keys.count c
  have wt : bitCount ((i.val : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have w1 := one_fit lay.keys.room
  refine Costed.block _ ?_ ?_ ?_ rfl
  · simp [stampOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, memoryAddresses,
      operands, Finsupp.update_apply, h.args.scores, h.args.last, idx, one, word, sp, lp,
      sn, ln, h.scores i, old, ws, wl, wi, wk, wa, wb, wo, wt, w1, fit.score_word hw i]
    omega
  · simp [stampOps, writesIn, Named.Op.lower, opWrite, evalOp, Finsupp.update_apply,
      h.args.last, word, lp, stampWrites]
  · simp [stampOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, h.args.scores,
      h.args.last, idx, one, word, sp, lp, sn, ln, nl, h.scores i, old]

#print axioms diff_bits
#print axioms stamp_run

end CVPRelease.WinnerRAM
