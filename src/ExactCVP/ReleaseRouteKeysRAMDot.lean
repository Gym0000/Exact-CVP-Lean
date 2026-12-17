import ExactCVP.ReleaseRouteKeysRAMClock

/-!
# Exact price of the nested dot product in KeyRow.text

These are exact-index refinements of the straight-line safety proofs in
ReleaseKeyRowDot. All blocks, states and invariants are the imported ones.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm renaming Memory → Mem, bits → mag

namespace CVPRelease.RouteKeysRAM.Clock

open KeyRow
open Slots (Exact)
variable {a : Request} {w : Window} {s : Mem} {i : Fin a.rows}

theorem dotInit_exact (l : Layout a w) (h : Stored a s)
    (idx : s 31 = (i.val : ℤ)) (height : s 24 = (a.rows : ℤ)) :
    Exact w (block dotInit) s 6 work (DotState a i a.m) := by
  have room := l.room
  have top := l.n_le
  have mat := l.matEnd
  have src := l.srcEnd
  have off := Nat.mul_le_mul_right a.m i.isLt.le
  have wi := addr (w := w) (p := i.val) (by unfold Request.n at top; omega)
  have wm := addr (w := w) (p := a.m) (by unfold Request.n at top; omega)
  have wr := addr (w := w) (p := a.rows) (by unfold Request.n at top; omega)
  change mag ((15*a.d : ℕ) : ℤ) ≤ _ at wr
  rw [Nat.cast_mul, Nat.cast_ofNat] at wr
  have wa := addr (w := w) (p := a.mat) (by omega)
  have wx := addr (w := w) (p := a.src) (by omega)
  have wp := addr (w := w) (p := i.val * a.m) (by omega)
  change mag (((i.val * a.m : ℕ) : ℤ)) ≤ _ at wp
  rw [Nat.cast_mul] at wp
  have zero : mag (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have run : Exact w (block dotInit) s 6 work (fun v =>
      v 40 = (a.m : ℤ) ∧ v 41 = 0 ∧ v 42 = ((a.mat + i.val * a.m : ℕ) : ℤ) ∧
      v 43 = ((a.src + a.rows : ℕ) : ℤ) ∧ v 44 = 0) := by
    apply Exact.block
    · simp [dotInit, safeBlock, safeOp, Named.Op.lower, instruction, eval,
        memoryAddresses, operands, Finsupp.update_apply, idx, height, h.cols, h.mat, h.src,
        wi, wm, wr, wa, wx, wp, zero]
      omega
    · simp [dotInit, writesIn, Named.Op.lower, writeAddress, work]
    · simp [dotInit, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, idx, height,
        h.cols, h.mat, h.src]
  apply run.mono Finset.Subset.rfl
  rintro v f ⟨v40,v41,v42,v43,v44⟩
  exact ⟨h.frame l (f.mono work_sub_writes), v40, by simp [v41, Request.acc_zero], v42, v43,
    by simp [v44]⟩

private theorem readPair {p q k : ℕ} (room : 256 < w.hi)
    (hp : 256 < p) (hq : 256 < q) (tp : p + k < w.hi) (tq : q + k < w.hi)
    (rp : s 42 = (p : ℤ)) (rq : s 43 = (q : ℤ)) (rk : s 44 = (k : ℤ))
    (wp : mag (s (p + k)) ≤ (w.env 0).width) (wq : mag (s (q + k)) ≤ (w.env 0).width) :
    Exact w (block pairOps) s 4 {45,46} (fun v => v 45 = s (p+k) ∧ v 46 = s (q+k)) := by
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
  apply Exact.block
  · simp [pairOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, rp, rq, rk, ep, eq,
      p45, q45, q46, wp, wq, wp', wq', wk, apk, aqk]
    omega
  · simp [pairOps, writesIn, Named.Op.lower, writeAddress]
  · simp [pairOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, rp, rq, rk,
      ep, eq, p45, q45, q46]

variable {r : ℕ}

private theorem add_run (l : Layout a w) (hr : r < a.m)
    (h : DotState a i (r+1) s) (k : Fin a.m) (hk : k.val = a.m - (r+1))
    (bit : s 45 = ((a.M i k).val : ℤ)) (x : s 46 = a.x (k.natAdd a.rows)) :
    Exact w (block addOps) s 5 work (DotState a i r) := by
  have room := l.room
  have wide := l.wide
  unfold Request.n at wide
  have w40 : mag (s 40) ≤ (w.env 0).width := by
    rw [h.count, Setup.bits_nat]
    exact (Setup.size_self _).trans (by omega)
  have w41 : mag (s 41) ≤ (w.env 0).width := by
    rw [h.sum]
    exact (a.acc_bits ..).trans (by omega)
  have w44 : mag (s 44) ≤ (w.env 0).width := by
    rw [h.col, Setup.bits_nat]
    exact (Setup.size_self _).trans (by omega)
  have w45 : mag (s 45) ≤ (w.env 0).width := by
    rw [bit]
    exact (a.bit_bits ..).trans (by omega)
  have w46 : mag (s 46) ≤ (w.env 0).width := by
    rw [x]
    exact (a.input_bits _).trans (by omega)
  have wp : mag (s 45 * s 46) ≤ (w.env 0).width := by
    rw [bit, x]
    exact (a.prod_bits ..).trans (by omega)
  have one : mag (1 : ℤ) ≤ (w.env 0).width := show 1 ≤ _ by omega
  have run : Exact w (block addOps) s 5 work (fun v =>
      v 40 = s 40 - 1 ∧ v 41 = s 41 + s 45 * s 46 ∧ v 42 = s 42 ∧ v 43 = s 43 ∧
      v 44 = s 44 + 1) := by
    apply Exact.block
    · simp [addOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
        memoryAddresses, operands, Finsupp.update_apply, w40, w41, w44, w45, w46, wp, one]
      omega
    · simp [addOps, writesIn, Named.Op.lower, writeAddress, work]
    · simp [addOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply]
  apply run.mono Finset.Subset.rfl
  rintro v f ⟨v40,v41,v42,v43,v44⟩
  refine ⟨h.input.frame l (f.mono work_sub_writes), by have := h.count; omega, ?_,
    v42.trans h.row, v43.trans h.tail, by have := h.col; omega⟩
  rw [v41, h.sum, bit, x, show a.m - r = k.val+1 by omega, a.acc_succ, ← hk]

private theorem dot_round (l : Layout a w) (hr : r < a.m) (h : DotState a i (r+1) s) :
    Exact w (.seq (block pairOps) (block addOps)) s (4+5) work (DotState a i r) := by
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
  have seq := pair.seq (F := work) (j := 5) (t' := block addOps) sub
    (next := DotState a i r) (by
      rintro v f ⟨v45,v46⟩
      have hv : DotState a i (r+1) v :=
        ⟨h.input.frame l (f.mono (sub.trans work_sub_writes)),
         (f 40 (by decide)).trans h.count, (f 41 (by decide)).trans h.sum,
         (f 42 (by decide)).trans h.row, (f 43 (by decide)).trans h.tail,
         (f 44 (by decide)).trans h.col⟩
      exact add_run l hr hv k rfl (v45.trans mp) (v46.trans xp))
  exact seq

/-- The matrix and coefficient pointers advance together via the same column offset.
The zero-column case still pays initialization and loop exit. -/
theorem dot_exact (l : Layout a w) (h : Stored a s)
    (idx : s 31 = (i.val : ℤ)) (height : s 24 = (a.rows : ℤ)) :
    Exact w dotText s (6 + (a.m * 12 + 3)) work (fun v => v 41 = a.acc i a.m) := by
  apply (dotInit_exact l h idx height).seq Finset.Subset.rfl
  intro v _ init
  have cnt : a.m ≤ w.hi := (Nat.le_add_left _ a.rows).trans l.n_le
  have loop := Clock.fixed (r := r[40]) (I := DotState a i)
    (b := .seq (block pairOps) (block addOps)) (k := 4+5)
    (E := work) l.room (by simp [work, show ctl = 256 from rfl]) cnt init
    (fun _ _ g => g.count) (by
      intro j t g
      have f : SameOutside work t (t.update ctl 1) :=
        (SameOutside.refl work t).update (by simp [work, show ctl = 256 from rfl]) 1
      refine ⟨g.input.frame l (f.mono work_sub_writes), ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [Finsupp.update_apply, show ctl = 256 from rfl, g.count, g.sum, g.row, g.tail, g.col])
    (fun _ _ hj g => dot_round l hj g)
  exact loop.mono Finset.Subset.rfl (fun _ _ g => by simpa using g.sum)

end CVPRelease.RouteKeysRAM.Clock
