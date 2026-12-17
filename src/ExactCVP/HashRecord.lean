import ExactCVP.Base
import ExactCVP.HashRows
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

namespace HashRAM

/-
  40 remaining records, 41 input row pointer, 42 record number, 43 one,
  44 and 45 addresses of the two stores. Key values arrive in 33 and 34.
-/
def recordInit : Ops :=
  [.const r[42] 0, .const r[43] 1,
   .add r[40] r[202] r[42], .add r[41] r[208] r[42]]

def recordNext : Ops :=
  [.add r[44] r[209] r[42], .add r[45] r[210] r[42],
   .add r[41] r[41] r[201], .add r[42] r[42] r[43], .sub r[40] r[40] r[43]]

def recordStores : Ops := [.store r[44] r[33], .store r[45] r[34]]

def recordBody : Text :=
  .seq rowCode (.seq (block recordNext) (block recordStores))

def cursor (u n xp i : ℕ) (s : Memory) : Prop :=
  s 40 = ((u-i : ℕ) : ℤ) ∧ s 41 = ((xp+i*n : ℕ) : ℤ) ∧
    s 42 = (i : ℤ) ∧ s 43 = 1

theorem recordInit_run {w : Window} {m : Memory} {u xp : ℕ} (n : ℕ)
    (room : 256 < w.hi) (hu : u ≤ w.hi) (hx : xp ≤ w.hi)
    (ru : m 202 = (u : ℤ)) (rx : m 208 = (xp : ℤ)) :
    Runs w (block recordInit) m 4 temps (cursor u n xp 0) := by
  unfold recordInit
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, ru, rx]
    repeat' apply And.intro
    all_goals first | omega | apply operandBound; omega
  · simp [writesIn, Named.Op.lower, Op.writeAddress]
  · simp [cursor, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, ru, rx]

theorem recordNext_run {w : Window} {m : Memory} {u n xp l r : ℕ}
    (i : Fin u) (room : 256 < w.hi) (hx : xp+u*n ≤ w.hi)
    (hl : l+u ≤ w.hi) (hr : r+u ≤ w.hi)
    (rn : m 201 = (n : ℤ)) (rl : m 209 = (l : ℤ)) (rr : m 210 = (r : ℤ))
    (inv : cursor u n xp i.val m) :
    Runs w (block recordNext) m 5 (Finset.Ico 40 46)
      (fun z => cursor u n xp (i.val+1) z ∧ z 44 = ((l+i.val : ℕ) : ℤ) ∧
        z 45 = ((r+i.val : ℕ) : ℤ)) := by
  obtain ⟨cnt, ptr, idx, one⟩ := inv
  have rowBd := rowEnd i hx
  unfold recordNext
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, rn, rl, rr, cnt, ptr, idx, one]
    repeat' apply And.intro
    all_goals first | omega | apply operandBound; omega
  · simp [writesIn, Named.Op.lower, Op.writeAddress]
  · simp [cursor, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, rn, rl, rr,
      cnt, ptr, idx, one, Nat.succ_mul]
    omega

theorem recordStores_run {w : Window} {m : Memory} {p q b c : ℕ}
    (lo : 256 < p) (sep : p < q) (hi : q < w.hi) (hb : b ≤ w.hi) (hc : c ≤ w.hi)
    (rp : m 44 = (p : ℤ)) (rq : m 45 = (q : ℤ))
    (rb : m 33 = (b : ℤ)) (rc : m 34 = (c : ℤ)) :
    Runs w (block recordStores) m 2 {p, q} (fun z => z p = (b : ℤ) ∧ z q = (c : ℤ)) := by
  have p45 : 45 ≠ p := by omega
  have p34 : 34 ≠ p := by omega
  unfold recordStores
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, rp, rq, rb, rc, p45, p34]
    repeat' apply And.intro
    all_goals first | omega | apply operandBound; omega
  · simp [writesIn, Named.Op.lower, Op.writeAddress, Op.eval, Finsupp.update_apply, rp, rq, p45]
  · simp [evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, rp, rq, rb, rc,
      p45, p34, sep.ne]

/-- One record writes just the scratch area and its two output cells. -/
theorem record_run {w : Window} {m : Memory} {u n k ep ap xp l r : ℕ}
    {e : Fin k → Bool} {a : Fin k → Fin n → Bool} {x : Fin n → Bool}
    (i : Fin u) (lo : 256 < ep) (he : ep+k ≤ ap) (ha : ap+k*n ≤ xp)
    (hx : xp+u*n ≤ l) (hl : l+u ≤ r) (hr : r+u ≤ w.hi) (keys : 2^k ≤ w.hi)
    (rn : m 201 = (n : ℤ)) (rk : m 203 = (k : ℤ))
    (re : m 206 = (ep : ℤ)) (ra : m 207 = (ap : ℤ))
    (rl : m 209 = (l : ℤ)) (rr : m 210 = (r : ℤ))
    (maskBits : bitsAt m ep e) (rows : ∀ j, bitsAt m (ap+j.val*n) (a j))
    (input : bitsAt m (xp+i.val*n) x) (inv : cursor u n xp i.val m) :
    Runs w recordBody m (rowTicks k n + (5+2)) (temps ∪ {l+i.val, r+i.val})
      (fun z => cursor u n xp (i.val+1) z ∧ z (l+i.val) = (hash a x : ℤ) ∧
        z (r+i.val) = (Nat.xor (hash a x) (mask e) : ℤ)) := by
  have rowBd := rowEnd i hx
  have row := row_run lo (by omega) (by omega) (by omega) (by omega) (by omega)
    keys rn rk re ra inv.2.1 maskBits rows input
  have sub : work 40 ⊆ temps ∪ ({l+i.val, r+i.val} : Finset ℕ) :=
    Finset.Subset.trans (work_temps (by decide)) Finset.subset_union_left
  apply seq_sub row sub
  rintro y fy ⟨left, right⟩
  have cur : cursor u n xp i.val y := by
    simp only [cursor, fy 40 (by simp [in_work]), fy 41 (by simp [in_work]),
      fy 42 (by simp [in_work]), fy 43 (by simp [in_work])]
    exact inv
  have next := recordNext_run (w := w) i (by omega) (by omega) (by omega) (by omega)
    ((fy 201 (by simp [in_work])).trans rn) ((fy 209 (by simp [in_work])).trans rl)
    ((fy 210 (by simp [in_work])).trans rr) cur
  have sub' : Finset.Ico 40 46 ⊆ temps ∪ ({l+i.val, r+i.val} : Finset ℕ) := by
    intro d hd
    simp only [Finset.mem_Ico, Finset.mem_union, mem_temps] at hd ⊢
    omega
  apply seq_sub next sub'
  rintro s fs ⟨advanced, p, q⟩
  obtain ⟨hb, hc⟩ := hash_keys_lt e a x
  have store := recordStores_run (by omega) (by omega) (by omega)
    (hb.le.trans keys) (hc.le.trans keys) p q
    ((fs 33 (by simp)).trans left) ((fs 34 (by simp)).trans right)
  apply store.mono Finset.subset_union_right le_rfl
  intro z f h
  refine ⟨?_, h⟩
  have keep (d : ℕ) (hd : d ≤ 256) : z d = s d := f d (by simp; omega)
  simp only [cursor, keep 40 (by decide), keep 41 (by decide), keep 42 (by decide),
    keep 43 (by decide)]
  exact advanced

end HashRAM
end Pilot.B
