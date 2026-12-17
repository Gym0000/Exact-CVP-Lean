module

public import CVP.ResidentCommit

/-!
# One resident correction round

The caller supplies a copy of registers 18 through 25 immediately after
the score table. The program generates all candidates, scores them, restores
the parameters and copies the winning row into the current point. The same
descriptor and the same ordered move table can be used for the next round.
-/

@[expose] public section
namespace CVP.ResidentRound

open LinftySVP.Algorithm CVPBase.RAM CVPBase.Distance CVPBase.Selection
open CVP.FixedMoves CVP.ResidentSelect

def code (e : ℕ) : Program :=
  ResidentMoves.code e ++ ResidentRestore.code ++ ResidentCommit.code (e+96)

@[simp] theorem code_length (e : ℕ) : (code e).length = 109 := rfl

def steps (m n N : ℕ) := ResidentMoves.steps m n N + 17 + ResidentCommit.steps n

/-- The address of the last load and the widths of the eight saved values. -/
def restoreWidth (m n N : ℕ) (l : Rows.Layout) (base cp up : ℕ) :=
  (base+N+7).size + m.size + n.size + l.matrix.size + l.target.size +
    l.coeff.size + l.stride.size + cp.size + up.size

/-- Only the cells actually read by the three persistent operands need to
avoid the write interval. In particular the matrix may have padding. -/
structure Separated (m n N : ℕ) (l : Rows.Layout) (cp up : ℕ) : Prop where
  matrix : ∀ (i : Fin m) (j : Fin n),
    l.matrix + i.val * l.stride + j.val < cp ∨ cp+n ≤ l.matrix + i.val * l.stride + j.val
  target : ∀ i : Fin m, l.target + i.val < cp ∨ cp+n ≤ l.target + i.val
  moves : ∀ i < N, ∀ j : Fin n, up + i*n + j.val < cp ∨ cp+n ≤ up + i*n + j.val

variable {m n N g v base cp up e : ℕ} {P : Program} {l : Rows.Layout} {s : State}
  {mem a r : Memory} (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
  (c : Fin n → ℤ) (us : List (Fin n → ℤ))

/-- A simple layout places all three operands after the current point. -/
theorem Separated.of_high (matrix : cp+n ≤ l.matrix) (target : cp+n ≤ l.target)
    (moves : cp+n ≤ up) : Separated m n N l cp up :=
  ⟨fun _ _ => .inr (by omega), fun _ => .inr (by omega), fun _ _ _ => .inr (by omega)⟩

def rate (e : ℕ) (l : Rows.Layout) (base cp up N g v : ℕ) :=
  max (max (ResidentMoves.rate B t e l base cp up N g v)
    (Row.rate (restoreWidth m n N l base cp up)))
    (Row.rate (ResidentCommit.width (e+96) cp n (v+2)))

/-- The descriptor consists of eight actual memory words. The score and
candidate workspaces have arbitrary contents on entry. -/
structure Input (l : Rows.Layout) (base cp up : ℕ) (mem : Memory) : Prop where
  source : ResidentMoves.Input B t c us l base cp up mem
  room : base + (0 :: us).length + 8 ≤ l.coeff
  descriptor : ∀ j ≤ 7, mem (base + (0 :: us).length + j) = mem (18+j)
  separate : Separated m n (0 :: us).length l cp up

/-- The output point, winning index, original scores, candidate rows and
next invocation's inputs are all observations of a single memory. -/
structure Returned (l : Rows.Layout) (base cp up : ℕ) (mem r : Memory) : Prop where
  next : Input B t (advance B t us c) us l base cp up r
  answer : MoveAnswer B t c us l base r
  candidates : Batch.Cleared B t r l base (rows c us)
  registers : ∀ j, 18 ≤ j → j < 28 → r j = mem j
  gap : ∀ j, base + (0 :: us).length ≤ j → j < l.coeff → r j = mem j
  frame : ∀ j, l.coeff + (0 :: us).length * n ≤ j →
    (j < cp ∨ cp+n ≤ j) → r j = mem j

/-- Width for a subsequent call, including the case of a zero move. -/
theorem advance_bits (hc : ∀ j, bits (c j) ≤ v)
    (hu : ∀ u ∈ 0 :: us, ∀ j, bits (u j) ≤ v) (j : Fin n) :
    bits (advance B t us c j) ≤ v+2 :=
  ResidentGenerate.value_bits (hc j)
    (hu _ (List.mem_iff_getElem?.mpr ⟨_, (chosen_spec B t us c).found⟩) j)

private theorem header_bits (h : ResidentMoves.Input B t c us l base cp up mem)
    (j : ℕ) (hj : j ≤ 7) :
    bits (mem (18+j)) ≤ restoreWidth m n (0 :: us).length l base cp up := by
  have choices : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases choices with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals
    simp only [Nat.reduceAdd, h.header.rows, h.header.cols, h.header.matrix, h.header.target,
      h.header.coeff, h.header.stride, h.pointAddr, h.movesAddr]
    simp only [bits, CVPMachine.RAM.bits, Int.natAbs_natCast, restoreWidth]
    omega

private theorem restored (place : Structured.At P (e+79) ResidentRestore.code)
    (h : Input B t c us l base cp up mem) (answer : MoveAnswer B t c us l base a)
    (gap : ∀ j, base + (0 :: us).length ≤ j → j < l.coeff → a j = mem j) :
    let N := (0 :: us).length
    ∃ b, Path P 26 (Row.rate (restoreWidth m n N l base cp up)) (e+79) a (e+96) b 17 ∧
      (∀ j ≤ 7, b (18+j) = mem (18+j)) ∧ b 2 = a 2 ∧ b 3 = a 3 := by
  intro N
  have copy (j : ℕ) (hj : j ≤ 7) : a (base+N+j) = mem (18+j) :=
    (gap _ (Nat.le_add_right ..) (by have := h.room; omega)).trans (h.descriptor j hj)
  have last : (base+N+7).size ≤ restoreWidth m n N l base cp up := by
    unfold restoreWidth
    omega
  obtain ⟨b, p, readBack, score, idx⟩ := ResidentRestore.restore place answer.baseReg
    answer.countReg h.source.header.low last (by
      intro j hj
      rw [copy j hj]
      exact header_bits B t c us h.source j hj)
  exact ⟨b, p, fun j hj => (readBack j hj).trans (copy j hj), score, idx⟩

private theorem row_end {i : ℕ} (hi : i < N) (room : l.coeff + N*n ≤ cp) :
    l.coeff + i*n + n ≤ cp := by
  have le := Nat.mul_le_mul_right n (show i+1 ≤ N from hi)
  rw [Nat.succ_mul] at le
  omega

private theorem update_input {d : Fin n → ℤ} (h : Input B t c us l base cp up mem)
    (registers : ∀ j, 18 ≤ j → j < 28 → r j = mem j)
    (desc : ∀ j ≤ 7, r (base + (0 :: us).length + j) = mem (base + (0 :: us).length + j))
    (frame : ∀ j, l.coeff + (0 :: us).length * n ≤ j → (j < cp ∨ cp+n ≤ j) → r j = mem j)
    (wrote : ∀ j : Fin n, r (cp + j.val) = d j) :
    Input B t d us l base cp up r := by
  have x := h.source
  have header : Batch.Header r l m n base (0 :: us).length := by
    refine ⟨x.header.low, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [registers _ (by decide) (by decide)]
    all_goals first | exact x.header.rows | exact x.header.cols | exact x.header.matrix
                    | exact x.header.target | exact x.header.coeff | exact x.header.stride
                    | exact x.header.table | exact x.header.length
  refine ⟨⟨header, (registers _ (by decide) (by decide)).trans x.pointAddr,
    (registers _ (by decide) (by decide)).trans x.movesAddr, x.scoreRoom,
    x.matrixLow, x.targetLow, x.currentLow, x.movesLow, ?_, ?_, wrote, ?_⟩,
    h.room, ?_, h.separate⟩
  · intro i j
    rw [frame _ (by have := x.matrixLow; omega) (h.separate.matrix i j), x.matrix]
  · intro i
    rw [frame _ (by have := x.targetLow; omega) (h.separate.target i), x.target]
  · intro i u hu j
    have hi := (List.getElem?_eq_some_iff.mp hu).choose
    rw [frame _ (by have := x.movesLow; omega) (h.separate.moves i hi j), x.moves i u hu j]
  · intro j hj
    rw [desc j hj, registers _ (by omega) (by omega), h.descriptor j hj]

private theorem retain_rows (h : ResidentMoves.Input B t c us l base cp up mem)
    (next : ResidentMoves.Input B t (advance B t us c) us l base cp up r)
    (data : Batch.Cleared B t a l base (rows c us))
    (same : ∀ j, 26 ≤ j → j < cp → r j = a j) :
    Batch.Cleared B t r l base (rows c us) := by
  unfold Batch.Cleared at data ⊢
  dsimp only at data ⊢
  refine ⟨data.matrixLow, data.targetLow, data.coeffLow, next.matrix, next.target, ?_⟩
  intro i z hz j
  have hi : i < (0 :: us).length := by
    simpa only [rows, List.length_map] using (List.getElem?_eq_some_iff.mp hz).choose
  have bound := row_end hi h.currentLow
  have := h.header.low
  have := h.scoreRoom
  rw [same _ (by omega) (by omega), data.coeff i z hz j]

private theorem retain_answer (h : ResidentMoves.Input B t c us l base cp up mem)
    (answer : MoveAnswer B t c us l base a)
    (data : Batch.Cleared B t r l base (rows c us))
    (same : ∀ j, 26 ≤ j → j < cp → r j = a j)
    (score : r 2 = a 2) (idx : r 3 = a 3) : MoveAnswer B t c us l base r := by
  have low := h.header.low
  have room := h.scoreRoom
  have high := h.currentLow
  have row : ResidentSelect.read n l r = advance B t us c := by
    funext j
    rw [ResidentSelect.read, idx, answer.idx, Int.toNat_natCast]
    unfold Batch.Cleared at data
    dsimp only at data
    refine data.coeff _ _ ?_ j
    rw [rows, List.getElem?_map, (chosen_spec B t us c).found]
    rfl
  refine ⟨idx.trans answer.idx, score.trans answer.score, ?_, row, ?_, ?_, ?_, ?_,
    (same _ (by decide) (by omega)).trans answer.baseReg,
    (same _ (by decide) (by omega)).trans answer.countReg⟩
  · intro i x hx
    have hi : i < (0 :: us).length := by
      simpa only [keys, rows, List.length_map] using (List.getElem?_eq_some_iff.mp hx).choose
    rw [same _ (by omega) (by omega), answer.table i x hx]
  · rw [idx]
    exact answer.choice
  · rw [idx]
    exact answer.stop
  · rw [idx]
    exact answer.descent
  · rw [row, ← answer.coeff]
    exact answer.hit

/-- From the resident operands and descriptor, execute all three fragments.
The last store copies the coefficient of column zero when the point is
nonempty. With zero columns the copy loop exits after its initial test. -/
theorem path (place : Structured.At P e (code e))
    (h : Input B t c us l base cp up mem)
    (mat : ∀ i j, (B i j).num.natAbs.size ≤ g)
    (target : ∀ i, (t i).num.natAbs.size ≤ g)
    (hc : ∀ j, bits (c j) ≤ v) (hu : ∀ u ∈ 0 :: us, ∀ j, bits (u j) ≤ v) :
    let N := (0 :: us).length
    ∃ r k, k ≤ steps m n N ∧
      Path P (cp+n) (rate B t e l base cp up N g v) e mem (e+109) r k ∧
      Returned B t c us l base cp up mem r := by
  intro N
  unfold code at place
  have restorePlace : Structured.At P (e+79) ResidentRestore.code := place.left.right
  have commitPlace : Structured.At P (e+96) (ResidentCommit.code (e+96)) := place.right
  obtain ⟨a, k, hk, p, data, ans, gap⟩ :=
    ResidentMoves.path B t c us place.left.left h.source mat target hc hu
  obtain ⟨b, q, loaded, score, idx⟩ := restored B t c us restorePlace h ans gap
  have low := h.source.header.low
  have room : base+N ≤ l.coeff := h.source.scoreRoom
  have high : l.coeff+N*n ≤ cp := h.source.currentLow
  have hi : index B t us c < N := (List.getElem?_eq_some_iff.mp (chosen_spec B t us c).found).choose
  have selected (j : Fin n) :
      b (l.coeff + index B t us c * n + j.val) = advance B t us c j := by
    have row := congrFun ans.coeff j
    rw [ResidentSelect.read, ans.idx, Int.toNat_natCast] at row
    exact (q.frame (by omega)).trans row
  have cols : b 19 = ↑n := (loaded 1 (by decide)).trans h.source.header.cols
  have dest : b 22 = ↑l.coeff := (loaded 4 (by decide)).trans h.source.header.coeff
  have cur : b 24 = ↑cp := (loaded 6 (by decide)).trans h.source.pointAddr
  obtain ⟨r, z, saved, copied⟩ := ResidentCommit.commit (v := v+2) commitPlace
    (idx.trans ans.idx) cols dest cur (by omega) (by omega) (row_end hi high)
    (fun j => by rw [selected j]; exact advance_bits B t c us hc hu j)
  have same (j : ℕ) (hj : 26 ≤ j) (hj' : j < cp) : r j = a j :=
    (saved j hj' (.inr (.inr (by omega)))).trans (q.frame hj)
  have registers (j : ℕ) (hj : 18 ≤ j) (hj' : j < 28) : r j = mem j := by
    rcases lt_or_ge j 26 with h26 | h26
    · rw [saved j (by omega) (.inr (.inr (by omega)))]
      simpa only [Nat.add_sub_of_le hj] using loaded (j-18) (by omega)
    · rw [same j h26 (by omega)]
      rcases show j = 26 ∨ j = 27 by omega with rfl | rfl
      · exact ans.baseReg.trans h.source.header.table.symm
      · exact ans.countReg.trans h.source.header.length.symm
  have kept (j : ℕ) (hj : base+N ≤ j) (hj' : j < l.coeff) : r j = mem j :=
    (same _ (by omega) (by omega)).trans (gap _ hj hj')
  have frame (j : ℕ) (hj : l.coeff + N*n ≤ j) (out : j < cp ∨ cp+n ≤ j) :
      r j = mem j := by
    refine Eq.trans ?_ (p.frame hj)
    rcases out with lt | ge
    · exact same _ (by omega) lt
    · exact (z.frame ge).trans (q.frame (by omega))
  have next := update_input B t c us h registers
    (fun j hj => kept _ (by omega) (by have := h.room; omega)) frame
    (fun j => (copied j).trans (selected j))
  have rowsKept := retain_rows B t c us h.source next.source data same
  have result := retain_answer B t c us h.source ans rowsKept same
    ((saved 2 (by omega) (.inl rfl)).trans score) ((saved 3 (by omega) (.inr (.inl rfl))).trans idx)
  refine ⟨r, k+17+ResidentCommit.steps n, Nat.add_le_add_right ?_ _,
    ?_, next, result, rowsKept, registers, kept, frame⟩
  · exact Nat.add_le_add_right hk _
  · have first := (p.widen (show l.coeff + N*n ≤ cp+n by omega)).mono_rate
      (le_max_left _ (Row.rate (restoreWidth m n N l base cp up)))
    have second := (q.widen (show 26 ≤ cp+n by omega)).mono_rate
      (le_max_right (ResidentMoves.rate B t e l base cp up N g v) _)
    exact ((first.seq second).mono_rate (le_max_left ..)).seq (z.mono_rate (le_max_right ..))

/-- Read the point from its fixed destination after the commit. -/
def point (n cp : ℕ) (r : Memory) (j : Fin n) : ℤ := r (cp+j.val)

variable {B t c us}

/-- The host may use scratch registers and any gap after the descriptor,
for example to decrement a pass counter before re-entering the round. -/
theorem Input.congr (h : Input B t c us l base cp up mem)
    (registers : ∀ j, 18 ≤ j → j < 28 → r j = mem j)
    (desc : ∀ j ≤ 7, r (base + (0 :: us).length + j) = mem (base + (0 :: us).length + j))
    (upper : ∀ j, l.coeff ≤ j → r j = mem j) :
    Input B t c us l base cp up r :=
  update_input B t c us h registers desc
    (fun j hj _ => upper j ((Nat.le_add_right ..).trans hj))
    (fun j => (upper _ (by have := h.source.currentLow; omega)).trans (h.source.current j))

theorem Returned.point_eq (out : Returned B t c us l base cp up mem r) :
    point n cp r = advance B t us c :=
  funext out.next.source.current

theorem Returned.hit (out : Returned B t c us l base cp up mem r) :
    Candidates.Closest B t (point n cp r) ↔ ∃ z ∈ rows c us, Candidates.Closest B t z := by
  rw [out.point_eq, ← out.answer.coeff]
  exact out.answer.hit

theorem Returned.stop (out : Returned B t c us l base cp up mem r) :
    r 3 = 0 ↔ point n cp r = c := by
  rw [out.point_eq]
  exact out.answer.stop

private theorem well_formed {k : ℕ} {out : State} (well : WellFormed s)
    (support : out ∈ (run P k s).support) : WellFormed out := by
  induction k generalizing s with
  | zero =>
    rw [run_zero, PMF.mem_support_pure_iff] at support
    exact support.symm ▸ well
  | succ k ih =>
    obtain ⟨u, hu, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp support
    exact ih (step_wellFormed P s u well hu) h

variable (B t c us)

/-- A return to the host program at the very next instruction. Both the
charged clock and the sparse peak refer to that same continuing state. -/
theorem embedded (place : Structured.At P s.pc (code s.pc))
    (live : s.halted = false) (well : WellFormed s)
    (h : Input B t c us l base cp up s.mem)
    (mat : ∀ i j, (B i j).num.natAbs.size ≤ g)
    (target : ∀ i, (t i).num.natAbs.size ≤ g)
    (hc : ∀ j, bits (c j) ≤ v) (hu : ∀ u ∈ 0 :: us, ∀ j, bits (u j) ≤ v) :
    let N := (0 :: us).length
    ∃ r k, k ≤ steps m n N ∧ run P k s = PMF.pure r ∧
      r.pc = s.pc + 109 ∧ r.halted = false ∧ WellFormed r ∧
      Returned B t c us l base cp up s.mem r.mem ∧
      r.time ≤ s.time + k * rate B t s.pc l base cp up N g v ∧
      r.peak ≤ s.peak + 2 * (r.time - s.time) := by
  obtain ⟨u, k, hk, p, ret⟩ := path B t c us place h mat target hc hu
  obtain ⟨r, law, pc, memory, live', clock⟩ := p.run_eq s rfl rfl live
  have support : r ∈ (run P k s).support := by rw [law]; simp
  exact ⟨r, k, hk, law, pc, live', well_formed well support, memory.symm ▸ ret, clock,
    peak_le_initial_plus_twice_elapsed P k s r well support⟩

end CVP.ResidentRound
