import ExactCVP.ReleaseRouteKeysRAMDigit

/-!
# Count the two contiguous parts of the circular scan

In a suffix of length r, exactly min r (height - cut) digits follow
the longer path. The store proof refines ReleaseKeyRowScan at the exact clock.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm renaming Memory → Mem, bits → mag

namespace CVPRelease.RouteKeysRAM.Clock

open KeyRow
open Slots (Exact)
variable {a : Request} {w : Window} {s : Mem}
variable {i r : ℕ}

private theorem emit_run (l : Layout a w) (t : Fin a.n) (h : Cursor a t.val (r+1) s)
    (hr : r < a.n) (val : s 49 = a.key t) :
    Exact w (block emitOps) s 5 (emitWrites a t.val)
      (fun v => v 30 = (r : ℤ) ∧ v 31 = ((t.val+1 : ℕ) : ℤ) ∧
        v (a.dst+t.val) = a.key t) := by
  have room := l.room
  have lo := l.dstLow
  have top := l.dstEnd
  have hi : a.dst + t.val < w.hi := by omega
  have wi := addr (w := w) (p := t.val) (by omega)
  have wd := addr (w := w) (p := a.dst) (by omega)
  have wp := address_word hi.le
  rw [Nat.cast_add] at wp
  have ep : ((a.dst : ℤ) + t.val).toNat = a.dst + t.val := by omega
  have wc : mag (s 30) ≤ (w.env 0).width := by
    rw [h.count]
    exact address_word (hr.trans_le l.n_le)
  have one : mag (1 : ℤ) ≤ (w.env 0).width := show 1 ≤ _ by have := l.wide; omega
  have wv : mag (s 49) ≤ (w.env 0).width := val ▸ l.key_bits t
  apply Exact.block
  · simp [emitOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, h.input.dst, h.index,
      wi, wd, wp, ep, wc, one, wv]
    omega
  · simp [emitOps, writesIn, Named.Op.lower, writeAddress, eval,
      Finsupp.update_apply, h.input.dst, h.index, ep, emitWrites]
  · simp [emitOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      h.input.dst, h.count, h.index, val, ep, show 30 ≠ a.dst + t.val by omega,
      show 31 ≠ a.dst + t.val by omega]

/-- The single store extends the correct prefix and leaves the setup words live. -/
theorem emit_exact (l : Layout a w) (t : Fin a.n) (h : Cursor a t.val (r+1) s)
    (hr : r < a.n) (val : s 49 = a.key t) :
    Exact w (block emitOps) s 5 (writes a) (fun v =>
      Cursor a (t.val+1) r v ∧ (Scales a s → Scales a v)) := by
  apply (emit_run l t h hr val).mono (emit_sub t)
  rintro v f ⟨cnt,idx,hit⟩
  have low := l.dstLow
  constructor
  · refine ⟨h.input.frame l (f.mono (emit_sub t)), cnt, idx, ?_⟩
    intro b hb
    by_cases eq : b.val = t.val
    · exact (Fin.ext eq : b = t).symm ▸ hit
    · refine (f _ ?_).trans (h.done b (by omega))
      simp only [emitWrites, Finset.mem_insert, Finset.mem_singleton]
      omega
  · intro sc
    refine ⟨(f 21 ?_).trans sc.power, (f 23 ?_).trans sc.edge, (f 24 ?_).trans sc.height⟩ <;>
      simp only [emitWrites, Finset.mem_insert, Finset.mem_singleton] <;> omega

theorem scan_exact (l : Layout a w) (digit : Text) (start len : ℕ)
    (scaled : Prop) (cost price : ℕ → ℕ)
    (exit : cost 0 = 3)
    (charge : ∀ j < len, cost (j+1) = 1+(price (start+len-(j+1))+5)+2+cost j)
    (bound : start + len ≤ a.n) (init : Cursor a start len s)
    (sc : scaled → Scales a s)
    (step : ∀ (v : Mem) (t : Fin a.n), start ≤ t.val → t.val < start + len →
      Stored a v → v 31 = (t.val : ℤ) → (scaled → Scales a v) →
      Exact w digit v (price t.val) work (fun z => z 49 = a.key t)) :
    Exact w (scan digit) s (cost len) (writes a) (Cursor a (start+len) 0) := by
  let I := fun (j : ℕ) (v : Mem) =>
    Cursor a (start+len-j) j v ∧ (scaled → Scales a v)
  have first : I len s := ⟨by simpa using init, sc⟩
  have ctrl : ctl ∈ work := by simp [work, show ctl = 256 from rfl]
  have size : len ≤ w.hi := (Nat.le_add_left ..).trans (bound.trans l.n_le)
  have path := countdown (I := I) (E := writes a) (r := r[30])
    (b := .seq digit (block emitOps)) (cost := cost)
    (price := fun j => price (start+len-(j+1))+5) l.room (work_sub_writes ctrl)
    size first (fun _ _ h => h.1.count)
    (by
      rintro j v ⟨h,g⟩
      have f := (SameOutside.refl work v).update ctrl 1
      exact ⟨h.frame l f, fun p => (g p).frame f⟩)
    exit charge (by
      rintro j v hj ⟨h,g⟩
      let t : Fin a.n := ⟨start+len-(j+1), by omega⟩
      have lo : start ≤ t.val := by dsimp [t]; omega
      have hi : t.val < start+len := by dsimp [t]; omega
      have next : start+len-j = t.val+1 := by dsimp [t]; omega
      refine (step v t lo hi h.input h.index g).seq work_sub_writes ?_
      intro z f val
      apply (emit_exact l t (h.frame l f) (by omega) val).mono Finset.Subset.rfl
      rintro y _ ⟨out,keep⟩
      exact ⟨next.symm ▸ out, fun p => keep ((g p).frame f)⟩)
  exact path.mono Finset.Subset.rfl (fun _ _ h => h.1)

def upperScanTicks (m rows cut r : ℕ) := r*(12*m+26) + min r (rows-cut) + 3

theorem upperScan_exact (l : Layout a w) (hj : 0 < a.j) (h : Cursor a 0 a.rows s)
    (sc : Scales a s) :
    Exact w (scan upperText) s (upperScanTicks a.m a.rows a.cut a.rows) (writes a)
      (Cursor a a.rows 0) := by
  have height : a.rows ≤ a.n := Nat.le_add_right ..
  have step := scan_exact l upperText 0 a.rows True (upperScanTicks a.m a.rows a.cut)
    (upperTicks a.m a.cut) (by simp [upperScanTicks]) (by
      intro j hj
      unfold upperScanTicks upperTicks scaleTicks
      rw [Nat.succ_mul]
      split <;> omega)
    (by omega) h (fun _ => sc) (by
      intro v t _ hi hv idx pow
      let b : Fin a.rows := ⟨t.val, by omega⟩
      exact upper_exact (i := b) l hv hj (pow trivial) idx)
  simpa using step

theorem parityScan_exact (l : Layout a w) (h : Cursor a i r s)
    (zone : a.j = 0 ∨ a.rows ≤ i) (total : i+r = a.n) :
    Exact w (scan parityText) s (scanCost r 4) (writes a) (Cursor a a.n 0) := by
  have step := scan_exact l parityText i r False (fun j => scanCost j 4) (fun _ => 4)
    rfl (by intro j _; unfold scanCost; omega) total.le h False.elim (by
      intro v t lo _ hv idx _
      exact parity_exact l hv t idx (by omega))
  rw [total] at step
  exact step

end CVPRelease.RouteKeysRAM.Clock
