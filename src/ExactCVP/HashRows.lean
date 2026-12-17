import ExactCVP.Base
import ExactCVP.HashDot
import ExactCVP.HashPack
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

namespace HashRAM

/-
  30 remaining rows, 31 current matrix row, 32 current mask bit,
  33 plain key, 34 masked key, 35 decoded masked bit.
  41 points at the input record and is preserved.
-/
def rowInit : Ops :=
  [.const r[33] 0, .const r[34] 0, .add r[30] r[203] r[33],
   .add r[31] r[207] r[33], .add r[32] r[206] r[33]]

def rowFold : Ops :=
  [.load r[35] r[32], .sub r[35] r[35] r[23],
   .add r[35] r[35] r[21], .emod r[35] r[35] r[24],
   .mul r[33] r[24] r[33], .add r[33] r[33] r[21],
   .mul r[34] r[24] r[34], .add r[34] r[34] r[35],
   .add r[31] r[31] r[201], .add r[32] r[32] r[23], .sub r[30] r[30] r[23]]

def rowBody : Text := .seq dotCode (block rowFold)
def rowCode : Text := .seq (block rowInit) (.whilePos r[30] rowBody)

def rowInv {k n : ℕ} (e : Fin k → Bool) (a : Fin k → Fin n → Bool)
    (x : Fin n → Bool) (ep ap i : ℕ) (s : Memory) : Prop :=
  s 30 = ((k-i : ℕ) : ℤ) ∧ s 31 = ((ap+i*n : ℕ) : ℤ) ∧ s 32 = ((ep+i : ℕ) : ℤ) ∧
    s 33 = (digits (hashBits a x) i : ℤ) ∧ s 34 = (digits (maskedBits e a x) i : ℤ)

theorem rowInit_run {w : Window} {m : Memory} {ep ap k n : ℕ}
    (e : Fin k → Bool) (a : Fin k → Fin n → Bool) (x : Fin n → Bool)
    (room : 256 < w.hi) (hk : k ≤ w.hi) (he : ep ≤ w.hi) (ha : ap ≤ w.hi)
    (rk : m 203 = (k : ℤ)) (re : m 206 = (ep : ℤ)) (ra : m 207 = (ap : ℤ)) :
    Runs w (block rowInit) m 5 (work 40) (rowInv e a x ep ap 0) := by
  unfold rowInit
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, rk, re, ra]
    repeat' apply And.intro
    all_goals first | omega | apply operandBound; omega
  · simp [writesIn, Named.Op.lower, Op.writeAddress, in_work]
  · simp [rowInv, digits_zero, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, rk, re, ra]

theorem rowEnd {d n base hi : ℕ} (i : Fin d) (fit : base+d*n ≤ hi) :
    base+i.val*n+n ≤ hi := by
  have h := Nat.mul_le_mul_right n i.isLt
  rw [Nat.succ_mul] at h
  omega

theorem rowFold_run {w : Window} {m : Memory} {ep ap k n : ℕ}
    {e : Fin k → Bool} {a : Fin k → Fin n → Bool} {x : Fin n → Bool}
    (i : Fin k) (room : 256 < w.hi) (he : ep+k ≤ w.hi) (ha : ap+k*n ≤ w.hi)
    (keys : 2^k ≤ w.hi) (rn : m 201 = (n : ℤ))
    (maskBit : m (ep+i.val) = tag (e i))
    (bit : m 21 = ((dot (a i) x).toNat : ℤ)) (one : m 23 = 1) (two : m 24 = 2)
    (inv : rowInv e a x ep ap i.val m) :
    Runs w (block rowFold) m 11 (work 40) (rowInv e a x ep ap (i.val+1)) := by
  obtain ⟨cnt, row, ptr, left, right⟩ := inv
  have leftBd := digits_bound (hashBits a x) i
  have rightBd := digits_bound (maskedBits e a x) i
  have rowBd := rowEnd i ha
  have tagBd := tag_bounds (e i)
  have eBd := bool_bounds (e i)
  have dBd := bool_bounds (dot (a i) x)
  have xorBd := bool_bounds (bne (dot (a i) x) (e i))
  unfold rowFold
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, rn, cnt, row, ptr, left, right, bit, one, two,
      indexNat, maskBit, tag_sub, xor_digit]
    repeat' apply And.intro
    all_goals first | omega | apply operandBound; omega
  · simp [writesIn, Named.Op.lower, Op.writeAddress, in_work]
  · simp [rowInv, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, rn, cnt, row,
      ptr, left, right, bit, one, two, indexNat, maskBit, tag_sub, xor_digit,
      digits_step, hashBits, maskedBits, Nat.succ_mul]
    omega

/-- Sequence a subroutine that uses a smaller set of scratch registers.
The continuation can still use the subroutine's stronger frame. -/
theorem seq_sub {w : Window} {t u : Text} {m : Memory} {a b : ℕ}
    {E F : Finset ℕ} {p q : Memory → Prop}
    (first : Runs w t m a E p) (sub : E ⊆ F)
    (next : ∀ s, SameOutside E m s → p s → Runs w u s b F q) :
    Runs w (.seq t u) m (a+b) F q :=
  (first.seq next).mono (Finset.union_subset sub (Finset.Subset.refl _)) le_rfl
    (fun _ _ h => h)

theorem rowBody_run {w : Window} {m : Memory} {ep ap q k n : ℕ}
    {e : Fin k → Bool} {a : Fin k → Fin n → Bool} {x : Fin n → Bool}
    (i : Fin k) (lo : 256 < ep) (al : 256 < ap) (ql : 256 < q)
    (he : ep+k ≤ w.hi) (ha : ap+k*n ≤ w.hi) (hq : q+n ≤ w.hi)
    (keys : 2^k ≤ w.hi) (rn : m 201 = (n : ℤ)) (point : m 41 = (q : ℤ))
    (maskBit : m (ep+i.val) = tag (e i))
    (row : bitsAt m (ap+i.val*n) (a i)) (input : bitsAt m q x)
    (inv : rowInv e a x ep ap i.val m) :
    Runs w rowBody m (5 + (n*(11+3)+3) + 11) (work 40)
      (rowInv e a x ep ap (i.val+1)) := by
  have prod := dot_run (by omega) ql (rowEnd i ha) hq rn inv.2.1 point row input
  apply seq_sub prod (work_mono (by decide))
  rintro s fr ⟨bit, one, two⟩
  have reg := (fr 201 (by simp [in_work])).trans rn
  have em := (fr (ep+i.val) (by rw [in_work]; omega)).trans maskBit
  apply rowFold_run i (by omega) he ha keys reg em bit one two
  simp only [rowInv, fr 30 (by simp [in_work]), fr 31 (by simp [in_work]),
    fr 32 (by simp [in_work]), fr 33 (by simp [in_work]), fr 34 (by simp [in_work])]
  exact inv

def rowTicks (k n : ℕ) : ℕ := 5 + (k*((5 + (n*(11+3)+3) + 11)+3)+3)

/-- Compute both keys of one record by visiting each matrix row in order. -/
theorem row_run {w : Window} {m : Memory} {ep ap q k n : ℕ}
    {e : Fin k → Bool} {a : Fin k → Fin n → Bool} {x : Fin n → Bool}
    (lo : 256 < ep) (al : 256 < ap) (ql : 256 < q)
    (he : ep+k ≤ w.hi) (ha : ap+k*n ≤ w.hi) (hq : q+n ≤ w.hi)
    (keys : 2^k ≤ w.hi)
    (rn : m 201 = (n : ℤ)) (rk : m 203 = (k : ℤ))
    (re : m 206 = (ep : ℤ)) (ra : m 207 = (ap : ℤ)) (point : m 41 = (q : ℤ))
    (maskBits : bitsAt m ep e) (rows : ∀ i, bitsAt m (ap+i.val*n) (a i))
    (input : bitsAt m q x) :
    Runs w rowCode m (rowTicks k n) (work 40)
      (fun z => z 33 = (hash a x : ℤ) ∧ z 34 = (Nat.xor (hash a x) (mask e) : ℤ)) := by
  have room : 256 < w.hi := by omega
  have hk : k ≤ w.hi := by omega
  have start := rowInit_run e a x room hk (by omega) (by omega) rk re ra
  unfold rowTicks rowCode
  apply start.seq_same
  intro y fy init
  have path : Runs w (.whilePos r[30] rowBody) y (k*((5 + (n*(11+3)+3) + 11)+3)+3)
      (work 40) (rowInv e a x ep ap k) := by
    apply forward (I := rowInv e a x ep ap) room (ctrl_work _) hk init
    · exact fun _ _ h => h.1
    · intro i s h
      simpa [rowInv, Finsupp.update_apply, ctl_eq] using h
    · intro i s fs h
      have f := fy.trans fs
      exact rowBody_run i lo al ql he ha hq keys
        ((f 201 (by simp [in_work])).trans rn) ((f 41 (by simp [in_work])).trans point)
        ((f _ (by rw [in_work]; omega)).trans (maskBits i))
        (bitsAt_frame (rows i) f (fun j => by rw [in_work]; omega))
        (bitsAt_frame input f (fun j => by rw [in_work]; omega)) h
  apply path.result
  intro z _ h
  rw [← digits_masked, ← digits_hash]
  exact h.2.2.2

end HashRAM
end Pilot.B
