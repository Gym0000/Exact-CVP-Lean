import ExactCVP.ReleaseKeyRowDigit

/-! # Writing a contiguous interval with a counted physical loop -/

namespace CVPRelease.KeyRow

open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.CircleKeys
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {a : Request} {w : Window} {s u : Memory}

/-- The next free output index is in 31, with the remaining length in 30. -/
structure Cursor (a : Request) (i left : ℕ) (s : Memory) : Prop where
  input : Stored a s
  count : s 30 = left
  index : s 31 = i
  done : ∀ t : Fin a.n, t.val < i → s (a.dst + t.val) = a.key t

variable {i r : ℕ}

theorem Cursor.frame (h : Cursor a i r s) (l : Layout a w) (f : SameOutside work s u) :
    Cursor a i r u := by
  refine ⟨h.input.frame l (f.mono work_sub_writes), (f 30 (by simp [work])).trans h.count,
    (f 31 (by simp [work])).trans h.index, fun t ht => (f _ ?_).trans (h.done t ht)⟩
  have := l.dstLow
  simp only [work, Finset.mem_union, mem_rg, Finset.mem_singleton]
  omega

theorem Cursor.start (h : Stored a s) (count : s 30 = (r : ℤ)) (idx : s 31 = 0) :
    Cursor a 0 r s := ⟨h, count, idx, fun _ ht => (Nat.not_lt_zero _ ht).elim⟩

def emitOps : Ops :=
  [.add r[50] r[215] r[31], .const r[51] 1, .sub r[30] r[30] r[51],
   .add r[31] r[31] r[51], .store r[50] r[49]]

def emitWrites (a : Request) (i : ℕ) : Finset ℕ := {30,31,50,51,a.dst+i}

theorem emit_sub (t : Fin a.n) : emitWrites a t.val ⊆ writes a := by
  intro p
  simp only [emitWrites, Finset.mem_insert, Finset.mem_singleton, writes, scratch,
    Finset.mem_union, mem_rg]
  omega

private theorem emit_run (l : Layout a w) (t : Fin a.n) (h : Cursor a t.val (r+1) s)
    (hr : r < a.n) (val : s 49 = a.key t) :
    Runs w (block emitOps) s 5 (emitWrites a t.val)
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
  have wc : bits (s 30) ≤ (w.env 0).width := by
    rw [h.count]
    exact address_word (hr.trans_le l.n_le)
  have one : bits (1 : ℤ) ≤ (w.env 0).width := show 1 ≤ _ by have := l.wide; omega
  have wv : bits (s 49) ≤ (w.env 0).width := val ▸ l.key_bits t
  apply Runs.block
  · simp [emitOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, h.input.dst, h.index,
      wi, wd, wp, ep, wc, one, wv]
    omega
  · simp [emitOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval,
      Finsupp.update_apply, h.input.dst, h.index, ep, emitWrites]
  · simp [emitOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      h.input.dst, h.count, h.index, val, ep, show 30 ≠ a.dst + t.val by omega,
      show 31 ≠ a.dst + t.val by omega]

/-- The single store extends the correct prefix and leaves the setup words live. -/
theorem emit_next (l : Layout a w) (t : Fin a.n) (h : Cursor a t.val (r+1) s)
    (hr : r < a.n) (val : s 49 = a.key t) :
    Runs w (block emitOps) s 5 (writes a) (fun v =>
      Cursor a (t.val+1) r v ∧ (Scales a s → Scales a v)) := by
  apply (emit_run l t h hr val).mono (emit_sub t) le_rfl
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

def scan (digit : Text) : Text := .whilePos r[30] (.seq digit (block emitOps))

def scanCost (len cost : ℕ) := len * (cost + 5 + 3) + 3

/-- The same loop proof is used with two different fixed digit programs. The
positive upper scan retains the setup words through every back edge. -/
theorem scan_run (l : Layout a w) (digit : Text) (cost start len : ℕ) (scaled : Prop)
    (bound : start + len ≤ a.n) (init : Cursor a start len s)
    (sc : scaled → Scales a s)
    (step : ∀ (v : Memory) (t : Fin a.n), start ≤ t.val → t.val < start + len →
      Stored a v → v 31 = (t.val : ℤ) → (scaled → Scales a v) →
      Runs w digit v cost work (fun z => z 49 = a.key t)) :
    Runs w (scan digit) s (scanCost len cost) (writes a) (Cursor a (start+len) 0) := by
  let I := fun (j : ℕ) (v : Memory) =>
    Cursor a (start+len-j) j v ∧ (scaled → Scales a v)
  have first : I len s := ⟨by simpa using init, sc⟩
  have ctrl : ctl ∈ work := by simp [work, show ctl = 256 from rfl]
  have size : len ≤ w.hi := (Nat.le_add_left ..).trans (bound.trans l.n_le)
  have path := Runs.countdown (I := I) (E := writes a) (r := r[30])
    (body := .seq digit (block emitOps)) (ticks := cost + 5) l.room (work_sub_writes ctrl)
    size first (fun _ _ h => h.1.count)
    (by
      rintro j v ⟨h,g⟩
      have f := (SameOutside.refl work v).update ctrl 1
      exact ⟨h.frame l f, fun p => (g p).frame f⟩)
    (by
      rintro j v hj ⟨h,g⟩
      let t : Fin a.n := ⟨start+len-(j+1), by omega⟩
      have lo : start ≤ t.val := by dsimp [t]; omega
      have hi : t.val < start+len := by dsimp [t]; omega
      have next : start+len-j = t.val+1 := by dsimp [t]; omega
      have get := (step v t lo hi h.input h.index g).mono (work_sub_writes (a := a)) le_rfl
        (next := fun z => z 49 = a.key t ∧ Cursor a t.val (j+1) z ∧ (scaled → Scales a z))
        (fun _ f val => ⟨val, h.frame l f, fun p => (g p).frame f⟩)
      apply get.seq_same
      rintro z _ ⟨val,cur,pow⟩
      apply (emit_next l t cur (by omega) val).result
      rintro y _ ⟨out,keep⟩
      exact ⟨next.symm ▸ out, fun p => keep (pow p)⟩)
  exact path.result (fun _ _ h => h.1)

theorem upperScan_run (l : Layout a w) (hj : 0 < a.j) (h : Cursor a 0 a.rows s)
    (sc : Scales a s) :
    Runs w (scan upperText) s (scanCost a.rows (upperCost a.m)) (writes a)
      (Cursor a a.rows 0) := by
  have height : a.rows ≤ a.n := Nat.le_add_right ..
  have step := scan_run l upperText (upperCost a.m) 0 a.rows True (by omega)
    h (fun _ => sc) (by
      intro v t _ hi hv idx pow
      let b : Fin a.rows := ⟨t.val, by omega⟩
      exact upper_run (i := b) l hv hj (pow trivial) idx)
  simpa using step

theorem parityScan_run (l : Layout a w) (h : Cursor a i r s)
    (zone : a.j = 0 ∨ a.rows ≤ i) (total : i+r = a.n) :
    Runs w (scan parityText) s (scanCost r 4) (writes a) (Cursor a a.n 0) := by
  have step := scan_run l parityText 4 i r False total.le h False.elim (by
    intro v t lo _ hv idx _
    exact parity_run l hv t idx (by omega))
  rw [total] at step
  exact step

end CVPRelease.KeyRow
