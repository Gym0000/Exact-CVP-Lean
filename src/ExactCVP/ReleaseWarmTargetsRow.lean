import ExactCVP.ReleaseWarmTargetsStore

/-!
# A complete single-row execution

All input loads precede both output stores. The one-row lemma therefore
requires separation only between the two output pairs. The enclosing loop
also protects the read-only arrays for later rows.
-/

namespace CVPRelease.WarmTargets

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, addressBits → addrBits
open LinftySVP.Algorithm.Structured.Op renaming instruction → instrOf, eval → evalOp,
  writeAddress → writtenAt

variable {W : Window} {s : Mem} {n b k p a c : ℕ} {v : Fin n → ℚ} {q : ℚ}
  {w : Fin n → Bool}

/-- No intermediate vector, row sum, or precomputed denominator is passed to the RAM. -/
theorem compute_runs (hp : 257 < p) (ha : 257 < a) (hc : 257 < c)
    (mp : p+n ≤ W.hi) (ma : a+2*n ≤ W.hi) (mc : c+2 ≤ W.hi)
    (wide : width n b ≤ W.width) (fields : ∀ i, Fits b (v i)) (qt : Fits b q)
    (args : TapeRAM.Args s p n) (matrix : s 202 = (a : ℤ)) (target : s 203 = (c : ℤ))
    (src : ArrayAt s a v) (tape : TapeRAM.Resident s p w) (t : PairAt s c q) :
    Runs W compute s (foldTicks n + (secondTicks n b + firstTicks n b)) computing
      (fun z => z 202 = ((a+2*n : ℕ) : ℤ) ∧ z 203 = ((c+2 : ℕ) : ℤ) ∧
        Ready (q + (-selected v w n / 2)) (-selected v w n / 2) n b z) := by
  obtain ⟨u, j, steps, hj, ⟨adv, acc⟩, frame, pre⟩ :=
    fold_runs ha hp ma mp wide fields args matrix src tape
  have fold : Trace W folding foldRow s u j := ⟨steps, frame, pre⟩
  obtain ⟨x, l, half, hl, res, bound⟩ := second_trace (by omega) wide acc
  have through : SameOutside folding s x :=
    frame.trans (half.frame.mono Finset.subset_union_left)
  have tx := t.keep (z := x) fun _ lo _ => fold_keep through _ (by omega)
  have addr : x 203 = (c : ℤ) := (through _ (by rw [mem_folding]; omega)).trans target
  obtain ⟨z, i, add, hi, same, next, ready⟩ := first_trace hc mc wide addr tx res qt bound
  have sub : temps ⊆ computing :=
    Finset.Subset.trans (show temps ⊆ folding from Finset.subset_union_left) Finset.subset_union_left
  have path : Trace W computing compute s z (j+(l+i)) :=
    (fold.mono Finset.subset_union_left).seq ((half.mono sub).seq add)
  exact ⟨z, _, path.steps, Nat.add_le_add hj (Nat.add_le_add hl hi),
    ⟨same.trans ((half.frame _ (by simp)).trans adv), next, ready⟩, path.frame, path.writes⟩

/-- Five independent base addresses. None occurs as a literal in the text. -/
structure Bases where
  tape : ℕ
  matrix : ℕ
  target : ℕ
  left : ℕ
  right : ℕ

def Bases.advance (d : Bases) (n i : ℕ) : Bases :=
  ⟨d.tape, d.matrix + 2*n*i, d.target + 2*i, d.left + 2*i, d.right + 2*i⟩

theorem advance_zero (d : Bases) (n : ℕ) : d.advance n 0 = d := by
  simp [Bases.advance]

theorem advance_next (d : Bases) (n i : ℕ) :
    (d.advance n i).advance n 1 = d.advance n (i+1) := by
  simp [Bases.advance, Nat.mul_succ, Nat.add_assoc]

/-- The values expected in the direct argument registers at any row boundary. -/
structure Regs (s : Mem) (d : Bases) (n k : ℕ) : Prop extends TapeRAM.Args s d.tape n where
  matrix : s 202 = (d.matrix : ℤ)
  target : s 203 = (d.target : ℤ)
  left : s 204 = (d.left : ℤ)
  right : s 205 = (d.right : ℤ)
  count : s 207 = (k : ℤ)

structure Area (W : Window) (p l : ℕ) : Prop where
  low : 257 < p
  high : p+l ≤ W.hi

structure RowSpace (W : Window) (d : Bases) (n : ℕ) : Prop where
  tape : Area W d.tape n
  matrix : Area W d.matrix (2*n)
  target : Area W d.target 2
  left : Area W d.left 2
  right : Area W d.right 2
  apartOut : apart d.left 2 d.right 2

variable {d : Bases}

/-- The complete physical row body, including both stores, advances all
four cursors. The count is decremented even when the row has no columns. -/
theorem single_row (room : RowSpace W d n) (hk : k+1 ≤ W.hi)
    (wide : width n b ≤ W.width) (fields : ∀ j, Fits b (v j)) (qt : Fits b q)
    (args : Regs s d n (k+1)) (src : ArrayAt s d.matrix v)
    (t : PairAt s d.target q) (tape : TapeRAM.Resident s d.tape w) :
    Runs W row s (rowTicks n b) (writes d.left d.right 1) (fun z =>
      Regs z (d.advance n 1) n k ∧
      PairAt z d.left (q + (-selected v w n / 2)) ∧ PairAt z d.right (-selected v w n / 2) ∧
      Fits (width n b) (q + (-selected v w n / 2)) ∧ Fits (halfBits n b) (-selected v w n / 2)) := by
  obtain ⟨x, j, step, cost, ⟨a, c, ready⟩, fr, pre⟩ :=
    compute_runs room.tape.low room.matrix.low room.target.low room.tape.high
      room.matrix.high room.target.high wide fields qt args.toArgs args.matrix args.target src tape t
  have before : Trace W computing compute s x j := ⟨step, fr, pre⟩
  obtain ⟨z, store, left, right, ma, mc, mu, mv, count⟩ := commit_trace
    room.left.low room.right.low room.left.high room.right.high room.apartOut hk wide
    ((fr 204 (by rw [mem_computing, mem_folding]; omega)).trans args.left)
    ((fr 205 (by rw [mem_computing, mem_folding]; omega)).trans args.right)
    ((fr 207 (by rw [mem_computing, mem_folding]; omega)).trans args.count) ready
  have sub : computing ⊆ writes d.left d.right 1 := by
    intro i h
    rw [mem_writes, mem_scratch]
    exact .inl (.inl h)
  have path : Trace W (writes d.left d.right 1) row s z (j+10) := (before.mono sub).seq store
  refine ⟨z, _, path.steps, Nat.add_le_add_right cost 10, ⟨?_, left, right, ready.leftBits,
    ready.rightBits⟩, path.frame, path.writes⟩
  have lu := room.left.low
  have lv := room.right.low
  have keep (i : ℕ) (lo : 200 ≤ i) (hi : i ≤ 201) : z i = s i :=
    path.frame _ (by rw [mem_writes, mem_scratch, mem_computing, mem_folding]; omega)
  refine ⟨⟨(keep _ le_rfl (by decide)).trans args.base,
    (keep _ (by decide) le_rfl).trans args.len⟩, ?_, ?_, ?_, ?_, count⟩
  · simpa [Bases.advance] using ma.trans a
  · simpa [Bases.advance] using mc.trans c
  · simpa [Bases.advance] using mu
  · simpa [Bases.advance] using mv

#print axioms compute_runs
#print axioms single_row

end CVPRelease.WarmTargets
