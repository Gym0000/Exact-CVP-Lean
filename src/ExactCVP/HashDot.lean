import ExactCVP.Base
import ExactCVP.HashCore
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

namespace HashRAM

/-
  20 remaining columns, 21 residue, 22 column number, 23 and 24 constants,
  25 and 26 pointers and decoded factors. The row and point pointers in 31
  and 41 are read-only throughout this inner loop.
-/
def dotInit : Ops :=
  [.const r[21] 0, .const r[22] 0, .const r[23] 1, .const r[24] 2,
   .add r[20] r[201] r[22]]

def dotProduct : Ops :=
  [.add r[25] r[31] r[22], .load r[25] r[25],
   .add r[26] r[41] r[22], .load r[26] r[26],
   .sub r[25] r[25] r[23], .sub r[26] r[26] r[23],
   .mul r[25] r[25] r[26]]

def dotAdvance : Ops :=
  [.add r[21] r[21] r[25], .emod r[21] r[21] r[24],
   .sub r[20] r[20] r[23], .add r[22] r[22] r[23]]

def dotBody : Text := .seq (block dotProduct) (block dotAdvance)
def dotCode : Text := .seq (block dotInit) (.whilePos r[20] dotBody)

def dotInv {n : ℕ} (a x : Fin n → Bool) (i : ℕ) (s : Memory) : Prop :=
  s 20 = ((n-i : ℕ) : ℤ) ∧ s 21 = ((partialDot a x i % 2 : ℕ) : ℤ) ∧
    s 22 = (i : ℤ) ∧ s 23 = 1 ∧ s 24 = 2

theorem dotInit_run {w : Window} {m : Memory} {n : ℕ} (a x : Fin n → Bool)
    (room : 256 < w.hi) (hn : n ≤ w.hi) (rn : m 201 = (n : ℤ)) :
    Runs w (block dotInit) m 5 (work 30) (dotInv a x 0) := by
  unfold dotInit
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, rn]
    repeat' apply And.intro
    all_goals first | omega | apply operandBound; omega
  · simp [writesIn, Named.Op.lower, Op.writeAddress, in_work]
  · simp [dotInv, partial_zero, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, rn]

theorem dotProduct_run {w : Window} {m : Memory} {p q i : ℕ} {a x : Bool}
    (hp : 256 < p) (hq : 256 < q) (ap : p+i < w.hi) (xp : q+i < w.hi)
    (row : m 31 = (p : ℤ)) (point : m 41 = (q : ℤ))
    (idx : m 22 = (i : ℤ)) (one : m 23 = 1)
    (ra : m (p+i) = tag a) (rx : m (q+i) = tag x) :
    Runs w (block dotProduct) m 7 (Finset.Ico 25 27)
      (fun z => z 25 = ((a.toNat * x.toNat : ℕ) : ℤ)) := by
  have an : p+i ≠ 25 := by omega
  have xn : q+i ≠ 25 := by omega
  have xn' : q+i ≠ 26 := by omega
  have atag := tag_bounds a
  have xtag := tag_bounds x
  have abit := bool_bounds a
  have xbit := bool_bounds x
  unfold dotProduct
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, row, point, idx, one, indexNat, an, xn, xn',
      ra, rx, tag_sub]
    repeat' apply And.intro
    all_goals first | omega | apply operandBound; omega
  · simp [writesIn, Named.Op.lower, Op.writeAddress]
  · simp [evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, row, point, idx, one,
      indexNat, an, xn, xn', ra, rx, tag_sub]

theorem dotAdvance_run {w : Window} {m : Memory} {n : ℕ} {a x : Fin n → Bool} (i : Fin n)
    (room : 256 < w.hi) (hn : n ≤ w.hi) (inv : dotInv a x i.val m)
    (prod : m 25 = (((a i).toNat * (x i).toNat : ℕ) : ℤ)) :
    Runs w (block dotAdvance) m 4 (work 30) (dotInv a x (i.val+1)) := by
  obtain ⟨cnt, acc, idx, one, two⟩ := inv
  have bound : 0 ≤ ((a i).toNat : ℤ) * (x i).toNat ∧ ((a i).toNat : ℤ) * (x i).toNat ≤ 1 := by
    cases a i <;> cases x i <;> decide
  unfold dotAdvance
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, cnt, acc, idx, one, two, prod]
    repeat' apply And.intro
    all_goals first | omega | apply operandBound; omega
  · simp [writesIn, Named.Op.lower, Op.writeAddress, in_work]
  · simp [dotInv, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      cnt, acc, idx, one, two, prod, partial_succ]
    omega

theorem dotBody_run {w : Window} {m : Memory} {p q n : ℕ} {a x : Fin n → Bool}
    (hp : 256 < p) (hq : 256 < q) (ap : p+n ≤ w.hi) (xp : q+n ≤ w.hi)
    (row : m 31 = (p : ℤ)) (point : m 41 = (q : ℤ)) (i : Fin n)
    (ra : m (p+i.val) = tag (a i)) (rx : m (q+i.val) = tag (x i))
    (inv : dotInv a x i.val m) :
    Runs w dotBody m 11 (work 30) (dotInv a x (i.val+1)) := by
  have mul := dotProduct_run hp hq (by omega : p+i.val < w.hi) (by omega)
    row point inv.2.2.1 inv.2.2.2.1 ra rx
  have step : Runs w (block dotProduct) m 7 (work 30)
      (fun z => dotInv a x i.val z ∧ z 25 = (((a i).toNat * (x i).toNat : ℕ) : ℤ)) := by
    apply mul.mono _ le_rfl
    · intro z fr h
      refine ⟨?_, h⟩
      simp only [dotInv, fr 20 (by simp), fr 21 (by simp), fr 22 (by simp),
        fr 23 (by simp), fr 24 (by simp)]
      exact inv
    · intro d hd
      simp only [in_work, Finset.mem_Ico] at *
      omega
  exact step.seq_same (fun _ _ h => dotAdvance_run i (by omega) (by omega) h.1 h.2)

/-- A full binary dot product, including the zero-column case. The two
constants are also returned so that the caller can decode the mask bit. -/
theorem dot_run {w : Window} {m : Memory} {p q n : ℕ} {a x : Fin n → Bool}
    (hp : 256 < p) (hq : 256 < q) (ap : p+n ≤ w.hi) (xp : q+n ≤ w.hi)
    (rn : m 201 = (n : ℤ)) (row : m 31 = (p : ℤ)) (point : m 41 = (q : ℤ))
    (ra : bitsAt m p a) (rx : bitsAt m q x) :
    Runs w dotCode m (5 + (n*(11+3)+3)) (work 30)
      (fun z => z 21 = ((dot a x).toNat : ℤ) ∧ z 23 = 1 ∧ z 24 = 2) := by
  have hi : n ≤ w.hi := by omega
  have room : 256 < w.hi := by omega
  apply (dotInit_run a x room hi rn).seq_same
  intro y fy init
  have path : Runs w (.whilePos r[20] dotBody) y (n*(11+3)+3) (work 30) (dotInv a x n) := by
    apply forward (I := dotInv a x) room (ctrl_work _) hi init
    · exact fun _ _ h => h.1
    · intro i s h
      simpa [dotInv, Finsupp.update_apply, ctl_eq] using h
    · intro i s fs h
      have f := fy.trans fs
      exact dotBody_run hp hq ap xp ((f 31 (by simp [in_work])).trans row)
        ((f 41 (by simp [in_work])).trans point) i
        ((f _ (by rw [in_work]; omega)).trans (ra i))
        ((f _ (by rw [in_work]; omega)).trans (rx i)) h
  apply path.result
  intro z _ h
  exact ⟨by rw [h.2.1, partial_full], h.2.2.2⟩

end HashRAM
end Pilot.B
