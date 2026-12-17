module

public import CVP.ResidentGenerate
public import CVP.ResidentSelect

/-!
# One embedded correction pass from the fixed move table

The program's 15-instruction candidate loop is followed by the 64-instruction
batch. The cleared matrix, target, current coefficients and ordered moves
are resident. Both the candidate and the score workspaces can be dirty.
The caller sees the actual winning record at the returned index.
-/

@[expose] public section
namespace CVP.ResidentMoves

open LinftySVP.Algorithm CVPBase.RAM CVPBase.Distance CVPBase.Selection
open CVP.FixedMoves CVP.ResidentSelect

def code (e : ℕ) : Program := ResidentGenerate.code e ++ Batch.code (e+15)

@[simp] theorem code_length (e : ℕ) : (code e).length = 79 := rfl

def steps (m n N : ℕ) := ResidentGenerate.steps n N + Batch.steps m n N

variable {m n g v base cp up e : ℕ} {P : Program} {l : Rows.Layout} {s : State}
  {mem : Memory} (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
  (c : Fin n → ℤ) (us : List (Fin n → ℤ))

def rate (e : ℕ) (l : Rows.Layout) (base cp up N g v : ℕ) :=
  max (Row.rate (ResidentGenerate.width e n N l.coeff cp up v))
    (fee B t (e+15) l base N g (v+2))

/-- The caller provides the zero move at position zero. Only input arrays
are specified. The two output regions have explicit disjoint bounds. -/
structure Input (l : Rows.Layout) (base cp up : ℕ) (mem : Memory) : Prop where
  header : Batch.Header mem l m n base (0 :: us).length
  pointAddr : mem 24 = ↑cp
  movesAddr : mem 25 = ↑up
  scoreRoom : base + (0 :: us).length ≤ l.coeff
  matrixLow : l.coeff + (0 :: us).length * n ≤ l.matrix
  targetLow : l.coeff + (0 :: us).length * n ≤ l.target
  currentLow : l.coeff + (0 :: us).length * n ≤ cp
  movesLow : l.coeff + (0 :: us).length * n ≤ up
  matrix : ∀ i j, mem (l.matrix + i.val * l.stride + j.val) =
    clear (denominator B t) (B i j)
  target : ∀ i, mem (l.target + i.val) = clear (denominator B t) (t i)
  current : ∀ j, mem (cp + j.val) = c j
  moves : ∀ i u, (0 :: us)[i]? = some u → ∀ j : Fin n, mem (up + i*n + j.val) = u j

private theorem generated (place : Structured.At P e (ResidentGenerate.code e))
    (h : Input B t c us l base cp up mem) (hc : ∀ j, bits (c j) ≤ v)
    (hu : ∀ u ∈ 0 :: us, ∀ j, bits (u j) ≤ v) :
    let N := (0 :: us).length
    ∃ r, Path P (l.coeff + N*n) (Row.rate (ResidentGenerate.width e n N l.coeff cp up v))
      e mem (e+15) r (ResidentGenerate.steps n N) ∧
      Batch.Header r l m n base N ∧ Batch.Cleared B t r l base (rows c us) ∧
      (∀ j, 8 ≤ j → j < l.coeff → r j = mem j) := by
  intro N
  have low := h.header.low
  have room : base + N ≤ l.coeff := h.scoreRoom
  have regs : ResidentGenerate.Ports mem n l.coeff cp up :=
    ⟨h.header.cols, h.header.coeff, h.pointAddr, h.movesAddr⟩
  have bounds (p : ℕ) (hp : p < N*n) :
      bits (mem (cp + p%n)) ≤ v ∧ bits (mem (up+p)) ≤ v := by
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
    have hi : p/n < (0 :: us).length := (Nat.div_lt_iff_lt_mul hn).mpr hp
    let j : Fin n := ⟨p%n, Nat.mod_lt _ hn⟩
    have eq : up + p/n * n + j.val = up+p := by
      rw [Nat.add_assoc, Nat.mul_comm (p/n)]
      exact congrArg (up + ·) (Nat.div_add_mod p n)
    constructor
    · rw [h.current j]
      exact hc j
    · rw [← eq, h.moves _ _ (List.getElem?_eq_getElem hi) j]
      exact hu _ (List.getElem_mem hi) j
  obtain ⟨r, path, kept, written⟩ := ResidentGenerate.generate place regs h.header.length
    (by omega) h.currentLow h.movesLow bounds
  refine ⟨r, path, ?_, ?_, kept⟩
  · refine ⟨low, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [kept _ (by decide) (by omega)]
    all_goals first | exact h.header.rows | exact h.header.cols | exact h.header.matrix
                    | exact h.header.target | exact h.header.coeff | exact h.header.stride
                    | exact h.header.table | exact h.header.length
  · unfold Batch.Cleared
    dsimp only
    rw [show (rows c us).length = N by simp [rows, N]]
    refine ⟨room.trans ((Nat.le_add_right ..).trans h.matrixLow),
      room.trans ((Nat.le_add_right ..).trans h.targetLow), room, ?_, ?_, ?_⟩
    · intro i j
      rw [path.frame (h.matrixLow.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))]
      exact h.matrix i j
    · intro i
      rw [path.frame (h.targetLow.trans (Nat.le_add_right ..))]
      exact h.target i
    · intro i z hz j
      rw [rows, List.getElem?_map, Option.map_eq_some_iff] at hz
      obtain ⟨u, found, rfl⟩ := hz
      have hi : i < N := (List.getElem?_eq_some_iff.mp found).choose
      have hi' := Nat.mul_le_mul_right n (show i+1 ≤ N from hi)
      rw [Nat.succ_mul] at hi'
      have hp : i*n + j.val < N*n := by omega
      rw [Nat.add_assoc, written _ hp, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt j.isLt, ← Nat.add_assoc up, h.current j, h.moves i u found j]
      rfl

/-- Exact sequential composition of candidate writing and batch scoring.
The result includes every original generated coefficient, not just the
winning row. -/
theorem path (place : Structured.At P e (code e))
    (h : Input B t c us l base cp up mem)
    (mat : ∀ i j, (B i j).num.natAbs.size ≤ g)
    (target : ∀ i, (t i).num.natAbs.size ≤ g)
    (hc : ∀ j, bits (c j) ≤ v) (hu : ∀ u ∈ 0 :: us, ∀ j, bits (u j) ≤ v) :
    let N := (0 :: us).length
    ∃ r k, k ≤ steps m n N ∧
      Path P (l.coeff + N*n) (rate B t e l base cp up N g v) e mem (e+79) r k ∧
      Batch.Cleared B t r l base (rows c us) ∧ MoveAnswer B t c us l base r ∧
      (∀ j, base + N ≤ j → j < l.coeff → r j = mem j) := by
  intro N
  unfold code at place
  obtain ⟨u, wrote, header, data, gap⟩ := generated B t c us place.left h hc hu
  have bounds (z : Fin n → ℤ) (hz : z ∈ rows c us) (j : Fin n) : bits (z j) ≤ v+2 := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    exact ResidentGenerate.value_bits (hc j) (hu y hy j)
  have len : (move c 0 :: us.map (move c)).length = N := by simp [N]
  have hb : Batch.Header u l m n base (move c 0 :: us.map (move c)).length :=
    len.symm ▸ header
  have right : Structured.At P (e+15) (Batch.code (e+15)) := place.right
  obtain ⟨r, k, hk, scored, answer⟩ := ResidentSelect.path B t (move c 0)
    (us.map (move c)) right hb data mat target bounds
  have kept := Batch.Data.keep data scored
  rw [len] at hk scored
  have room := h.scoreRoom
  have safe : base + N ≤ l.coeff + N*n := room.trans (Nat.le_add_right ..)
  exact ⟨r, _, Nat.add_le_add_left hk _,
    (wrote.mono_rate (le_max_left ..)).seq ((scored.widen safe).mono_rate (le_max_right ..)),
    kept, toMove B t c us answer, fun j hj hj' =>
      (scored.frame hj).trans (gap j (by have := h.header.low; omega) hj')⟩

/-- The single actual execution returns to the caller with an updated
clock. The entire fixed move table and all original operands survive. -/
theorem embedded (place : Structured.At P s.pc (code s.pc))
    (live : s.halted = false) (well : WellFormed s)
    (h : Input B t c us l base cp up s.mem)
    (mat : ∀ i j, (B i j).num.natAbs.size ≤ g)
    (target : ∀ i, (t i).num.natAbs.size ≤ g)
    (hc : ∀ j, bits (c j) ≤ v) (hu : ∀ u ∈ 0 :: us, ∀ j, bits (u j) ≤ v) :
    let N := (0 :: us).length
    ∃ r k, k ≤ steps m n N ∧ run P k s = PMF.pure r ∧
      r.pc = s.pc + 79 ∧ r.halted = false ∧
      Batch.Cleared B t r.mem l base (rows c us) ∧ MoveAnswer B t c us l base r.mem ∧
      (∀ j, l.coeff + N*n ≤ j → r.mem j = s.mem j) ∧
      r.time ≤ s.time + steps m n N * rate B t s.pc l base cp up N g v ∧
      r.peak ≤ s.peak + 2 * (r.time - s.time) := by
  obtain ⟨mem, k, hk, p, d, hwin, _⟩ := path B t c us place h mat target hc hu
  obtain ⟨r, law, pc, hout, live', clock⟩ := p.run_eq s rfl rfl live
  exact ⟨r, k, hk, law, pc, live', hout.symm ▸ d, hout.symm ▸ hwin,
    fun _ hj => by rw [hout]; exact p.frame hj,
    clock.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _),
    peak_le_initial_plus_twice_elapsed P k s r well (by rw [law]; simp)⟩

end CVP.ResidentMoves
