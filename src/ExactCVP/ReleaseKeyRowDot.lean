import ExactCVP.ReleaseKeyRowSpec

/-! # An increasing scan of a stored matrix row and the signed suffix -/

namespace CVPRelease.KeyRow

open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.CircleKeys
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {a : Request} {w : Window} {s u : Memory}

/-- 40 counts down, 41 accumulates, 42 and 43 are the two base addresses,
and 44 is the suffix index. -/
def dotInit : Ops :=
  [.mul r[42] r[31] r[211], .add r[42] r[214] r[42], .add r[43] r[213] r[24],
   .const r[41] 0, .const r[44] 0, .add r[40] r[211] r[44]]

def pairOps : Ops :=
  [.add r[45] r[42] r[44], .load r[45] r[45],
   .add r[46] r[43] r[44], .load r[46] r[46]]

def addOps : Ops :=
  [.mul r[45] r[45] r[46], .add r[41] r[41] r[45],
   .const r[47] 1, .add r[44] r[44] r[47], .sub r[40] r[40] r[47]]

def dotText : Text :=
  .seq (block dotInit) (.whilePos r[40] (.seq (block pairOps) (block addOps)))

structure DotState (a : Request) (i : Fin a.rows) (left : ℕ) (s : Memory) : Prop where
  input : Stored a s
  count : s 40 = (left : ℤ)
  sum : s 41 = a.acc i (a.m - left)
  row : s 42 = ((a.mat + i.val * a.m : ℕ) : ℤ)
  tail : s 43 = ((a.src + a.rows : ℕ) : ℤ)
  col : s 44 = ((a.m - left : ℕ) : ℤ)

variable {i : Fin a.rows}

theorem addr {p : ℕ} (hp : p ≤ w.hi) : addressBits p ≤ (w.env 0).width := address_word hp

theorem dotInit_run (l : Layout a w) (h : Stored a s)
    (idx : s 31 = (i.val : ℤ)) (height : s 24 = (a.rows : ℤ)) :
    Runs w (block dotInit) s 6 work (DotState a i a.m) := by
  have room := l.room
  have top := l.n_le
  have mat := l.matEnd
  have src := l.srcEnd
  have off := Nat.mul_le_mul_right a.m i.isLt.le
  have wi := addr (w := w) (p := i.val) (by unfold Request.n at top; omega)
  have wm := addr (w := w) (p := a.m) (by unfold Request.n at top; omega)
  have wr := addr (w := w) (p := a.rows) (by unfold Request.n at top; omega)
  change bits ((15*a.d : ℕ) : ℤ) ≤ _ at wr
  rw [Nat.cast_mul, Nat.cast_ofNat] at wr
  have wa := addr (w := w) (p := a.mat) (by omega)
  have wx := addr (w := w) (p := a.src) (by omega)
  have wp := addr (w := w) (p := i.val * a.m) (by omega)
  change bits (((i.val * a.m : ℕ) : ℤ)) ≤ _ at wp
  rw [Nat.cast_mul] at wp
  have zero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have run : Runs w (block dotInit) s 6 work (fun v =>
      v 40 = (a.m : ℤ) ∧ v 41 = 0 ∧ v 42 = ((a.mat + i.val * a.m : ℕ) : ℤ) ∧
      v 43 = ((a.src + a.rows : ℕ) : ℤ) ∧ v 44 = 0) := by
    apply Runs.block
    · simp [dotInit, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
        memoryAddresses, operands, Finsupp.update_apply, idx, height, h.cols, h.mat, h.src,
        wi, wm, wr, wa, wx, wp, zero]
      omega
    · simp [dotInit, writesIn, Named.Op.lower, Op.writeAddress, work]
    · simp [dotInit, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, idx, height,
        h.cols, h.mat, h.src]
  apply run.result
  rintro v f ⟨v40,v41,v42,v43,v44⟩
  exact ⟨h.frame l (f.mono work_sub_writes), v40, by simp [v41, Request.acc_zero], v42, v43,
    by simp [v44]⟩

private theorem readPair {p q k : ℕ} (room : 256 < w.hi)
    (hp : 256 < p) (hq : 256 < q) (tp : p + k < w.hi) (tq : q + k < w.hi)
    (rp : s 42 = (p : ℤ)) (rq : s 43 = (q : ℤ)) (rk : s 44 = (k : ℤ))
    (wp : bits (s (p + k)) ≤ (w.env 0).width) (wq : bits (s (q + k)) ≤ (w.env 0).width) :
    Runs w (block pairOps) s 4 {45,46} (fun v => v 45 = s (p+k) ∧ v 46 = s (q+k)) := by
  have ep : ((p : ℤ) + k).toNat = p + k := by omega
  have eq : ((q : ℤ) + k).toNat = q + k := by omega
  have p45 : p+k ≠ 45 := by omega
  have q45 : q+k ≠ 45 := by omega
  have q46 : q+k ≠ 46 := by omega
  have wp' := addr (w := w) (p := p) (by omega)
  have wq' := addr (w := w) (p := q) (by omega)
  have wk := addr (w := w) (p := k) (by omega)
  have apk := address_word tp.le
  have aqk := address_word tq.le
  rw [Nat.cast_add] at apk aqk
  apply Runs.block
  · simp [pairOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, rp, rq, rk, ep, eq,
      p45, q45, q46, wp, wq, wp', wq', wk, apk, aqk]
    omega
  · simp [pairOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [pairOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, rp, rq, rk,
      ep, eq, p45, q45, q46]

variable {r : ℕ}

private theorem add_run (l : Layout a w) (hr : r < a.m)
    (h : DotState a i (r+1) s) (k : Fin a.m) (hk : k.val = a.m - (r+1))
    (bit : s 45 = ((a.M i k).val : ℤ)) (x : s 46 = a.x (k.natAdd a.rows)) :
    Runs w (block addOps) s 5 work (DotState a i r) := by
  have room := l.room
  have wide := l.wide
  unfold Request.n at wide
  have w40 : bits (s 40) ≤ (w.env 0).width := by
    rw [h.count, Setup.bits_nat]
    exact (Setup.size_self _).trans (by omega)
  have w41 : bits (s 41) ≤ (w.env 0).width := by
    rw [h.sum]
    exact (a.acc_bits ..).trans (by omega)
  have w44 : bits (s 44) ≤ (w.env 0).width := by
    rw [h.col, Setup.bits_nat]
    exact (Setup.size_self _).trans (by omega)
  have w45 : bits (s 45) ≤ (w.env 0).width := by
    rw [bit]
    exact (a.bit_bits ..).trans (by omega)
  have w46 : bits (s 46) ≤ (w.env 0).width := by
    rw [x]
    exact (a.input_bits _).trans (by omega)
  have wp : bits (s 45 * s 46) ≤ (w.env 0).width := by
    rw [bit, x]
    exact (a.prod_bits ..).trans (by omega)
  have one : bits (1 : ℤ) ≤ (w.env 0).width := show 1 ≤ _ by omega
  have run : Runs w (block addOps) s 5 work (fun v =>
      v 40 = s 40 - 1 ∧ v 41 = s 41 + s 45 * s 46 ∧ v 42 = s 42 ∧ v 43 = s 43 ∧
      v 44 = s 44 + 1) := by
    apply Runs.block
    · simp [addOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
        memoryAddresses, operands, Finsupp.update_apply, w40, w41, w44, w45, w46, wp, one]
      omega
    · simp [addOps, writesIn, Named.Op.lower, Op.writeAddress, work]
    · simp [addOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply]
  apply run.result
  rintro v f ⟨v40,v41,v42,v43,v44⟩
  refine ⟨h.input.frame l (f.mono work_sub_writes), by have := h.count; omega, ?_,
    v42.trans h.row, v43.trans h.tail, by have := h.col; omega⟩
  rw [v41, h.sum, bit, x, show a.m - r = k.val+1 by omega, a.acc_succ, ← hk]

private theorem dot_round (l : Layout a w) (hr : r < a.m) (h : DotState a i (r+1) s) :
    Runs w (.seq (block pairOps) (block addOps)) s (4+5) work (DotState a i r) := by
  let k : Fin a.m := ⟨a.m - (r+1), by omega⟩
  have tp : a.mat + i.val * a.m + k.val < w.hi := by
    have := l.matEnd
    have := flat_bound i k
    omega
  have tq : a.src + a.rows + k.val < w.hi := by
    have := l.srcEnd
    unfold Request.n at this
    omega
  have xp : s (a.src + a.rows + k.val) = a.x (k.natAdd a.rows) := by
    rw [Nat.add_assoc]
    exact h.input.coeff (k.natAdd a.rows)
  have mp := h.input.entry i k
  have wide := l.wide
  have pair := readPair (p := a.mat + i.val * a.m) (q := a.src + a.rows)
    l.room (by have := l.matLow; omega) (by have := l.srcLow; omega) tp tq
    h.row h.tail h.col (by rw [mp]; exact (a.bit_bits ..).trans (by omega))
    (by rw [xp]; exact (a.input_bits _).trans (by omega))
  have sub : ({45,46} : Finset ℕ) ⊆ work := by
    intro p
    simp only [work, mem_rg, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  have seq := pair.seq (E := {45,46}) (F := work) (j := 5) (t₂ := block addOps)
    (next := DotState a i r) (by
      rintro v f ⟨v45,v46⟩
      have hv : DotState a i (r+1) v :=
        ⟨h.input.frame l (f.mono (sub.trans work_sub_writes)),
         (f 40 (by decide)).trans h.count, (f 41 (by decide)).trans h.sum,
         (f 42 (by decide)).trans h.row, (f 43 (by decide)).trans h.tail,
         (f 44 (by decide)).trans h.col⟩
      exact add_run l hr hv k rfl (v45.trans mp) (v46.trans xp))
  exact seq.mono (Finset.union_subset sub Finset.Subset.rfl) le_rfl (fun _ _ hv => hv)

/-- The matrix and coefficient pointers advance together via the same column offset.
The zero-column case still pays initialization and loop exit. -/
theorem dot_run (l : Layout a w) (h : Stored a s)
    (idx : s 31 = (i.val : ℤ)) (height : s 24 = (a.rows : ℤ)) :
    Runs w dotText s (6 + (a.m * 12 + 3)) work (fun v => v 41 = a.acc i a.m) := by
  apply (dotInit_run l h idx height).seq_same
  intro v _ init
  have cnt : a.m ≤ w.hi := (Nat.le_add_left _ a.rows).trans l.n_le
  have loop := Runs.countdown (r := r[40]) (I := DotState a i)
    (body := .seq (block pairOps) (block addOps)) (ticks := 4+5)
    (E := work) l.room (by simp [work, show ctl = 256 from rfl]) cnt init
    (fun _ _ g => g.count) (by
      intro j t g
      have f : SameOutside work t (t.update ctl 1) :=
        (SameOutside.refl work t).update (by simp [work, show ctl = 256 from rfl]) 1
      refine ⟨g.input.frame l (f.mono work_sub_writes), ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [Finsupp.update_apply, show ctl = 256 from rfl, g.count, g.sum, g.row, g.tail, g.col])
    (fun _ _ hj g => dot_round l hj g)
  exact loop.result (fun _ _ g => by simpa using g.sum)

end CVPRelease.KeyRow
