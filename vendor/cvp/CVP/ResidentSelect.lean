module

public import CVP.Candidates
public import CVP.Correction
public import CVPBase.Selection.BatchBounds

/-!
# Stable selection on resident rectangular inputs

The 64-instruction batch fragment computes every score and selects its
first minimum. The entry state belongs to the caller. No precondition
mentions the old values of the score table. Reading a record by the
returned index below is an observation, separate from serializing it.
-/

@[expose] public section
namespace CVP.ResidentSelect

open LinftySVP.Algorithm CVPBase.RAM CVPBase.Distance CVPBase.Selection
open CVP.Candidates

variable {m n g v base e : ℕ} {P : Program} {l : Rows.Layout} {s : State}
  {mem : Memory} (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
  (a : Fin n → ℤ) (xs : List (Fin n → ℤ))

/-- Observe the original coefficient cells at the index computed by the RAM. -/
def read (n : ℕ) (l : Rows.Layout) (mem : Memory) (j : Fin n) : ℤ :=
  mem (l.coeff + (mem 3).toNat * n + j.val)

structure Answer (l : Rows.Layout) (base : ℕ) (r : Memory) : Prop where
  idx : r 3 = ↑(position B t a xs)
  score : r 2 = key B t (best B t a xs)
  table : Program.ScoresAt r base ((a :: xs).map (key B t))
  found : (a :: xs)[(r 3).toNat]? = some (best B t a xs)
  first : FirstAt (squared B t) (a :: xs) (r 3).toNat
  coeff : read n l r = best B t a xs
  hit : Closest B t (read n l r) ↔ ∃ z ∈ a :: xs, Closest B t z
  baseReg : r 26 = ↑base
  countReg : r 27 = ↑(a :: xs).length

def fee (e : ℕ) (l : Rows.Layout) (base count g v : ℕ) :=
  Row.rate (Batch.width e l m n base count (g + (denominator B t).size) v)

/-- A path in the caller's program, suitable for further sequential composition. -/
theorem path (place : Structured.At P e (Batch.code e))
    (header : Batch.Header mem l m n base (a :: xs).length)
    (data : Batch.Cleared B t mem l base (a :: xs))
    (mat : ∀ i j, (B i j).num.natAbs.size ≤ g)
    (target : ∀ i, (t i).num.natAbs.size ≤ g)
    (bounded : ∀ z ∈ a :: xs, ∀ j, bits (z j) ≤ v) :
    let N := (a :: xs).length
    ∃ r k, k ≤ Batch.steps m n N ∧
      Path P (base + N) (fee B t e l base N g v) e mem (e+64) r k ∧
      Answer B t a xs l base r := by
  intro N
  unfold Batch.Cleared at data
  dsimp only at data
  -- Use both halves of Batch.code to retain the two registers which
  -- identify the caller's descriptor immediately after the scores.
  unfold Batch.code at place
  let w := Batch.width e l m n base N (g + (denominator B t).size) v
  obtain ⟨q, made, addr, cnt, tab⟩ :=
    Batch.produce (g := g + (denominator B t).size) place.left header data
      (fun i j => (clear_size ..).trans (Nat.add_le_add_right (mat i j) _))
      bounded (fun i => (clear_size ..).trans (Nat.add_le_add_right (target i) _))
  have hw : (base + (xs.map (key B t)).length).size ≤ w := by
    rw [List.length_map]
    exact (Nat.size_le_size (Nat.add_le_add_left (Nat.le_succ xs.length) base)).trans
      (show (base + N).size ≤ w from Nat.le_add_left ..)
  have hw' : (e+45+19).size ≤ w := by
    change (e+64).size ≤ w
    unfold w Batch.width
    omega
  have hkeys : ∀ y ∈ (a :: xs).map (key B t), bits y ≤ w := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    apply (key_size B t z mat target (bounded z hz)).trans
    unfold keyWidth w Batch.width Rows.width
    omega
  have right : Structured.At P (e+45) (Finish.code (e+45)) := place.right
  have cn : q 27 = ↑((xs.map (key B t)).length + 1) := by rw [List.length_map]; exact cnt
  obtain ⟨r, k, hk, scan, val, idx⟩ := Finish.path_run
    (x := key B t a) right addr cn header.low tab hw' hw hkeys
  have low : 8 ≤ base := by have := header.low; omega
  have run := made.seq ((scan.mono_rate (show Program.rate w ≤ Row.rate w from
    Nat.le_add_right ..)).widen (low.trans (Nat.le_add_right ..)))
  have table := tab.keep_of_path low scan
  have hi : r 3 = ↑(position B t a xs) := idx
  have hz := (best_spec B t a xs).1
  have winner := (firstMin_spec (key B t a) (xs.map (key B t))).1
  unfold position at hz
  rw [← List.map_cons, List.getElem?_map, hz] at winner
  have hc : read n l r = best B t a xs := by
    funext j
    rw [read, hi, Int.toNat_natCast]
    exact (data.keep run).coeff _ _ hz j
  refine ⟨r, _, ?_, run, hi, val.trans (Option.some.inj winner).symm, table, ?_, ?_, hc, ?_,
    (scan.frame (by decide : 8 ≤ 26)).trans addr, (scan.frame (by decide : 8 ≤ 27)).trans cnt⟩
  · rw [List.length_map] at hk
    unfold Batch.steps N
    rw [Nat.mul_add]
    simp only [List.length_cons]
    omega
  · rw [hi, Int.toNat_natCast]
    exact hz
  · rw [hi, Int.toNat_natCast]
    exact firstAt_by_key _ _ (key_le_iff B t) a xs
  · rw [hc]
    exact closest_iff B t a xs

/-- The returned clock and peak come from precisely the same state as
the coefficient cells. Execution continues at the instruction after the batch. -/
theorem embedded (place : Structured.At P s.pc (Batch.code s.pc))
    (live : s.halted = false) (well : WellFormed s)
    (header : Batch.Header s.mem l m n base (a :: xs).length)
    (data : Batch.Cleared B t s.mem l base (a :: xs))
    (mat : ∀ i j, (B i j).num.natAbs.size ≤ g)
    (target : ∀ i, (t i).num.natAbs.size ≤ g)
    (bounded : ∀ z ∈ a :: xs, ∀ j, bits (z j) ≤ v) :
    let N := (a :: xs).length
    ∃ r k, k ≤ Batch.steps m n N ∧ run P k s = PMF.pure r ∧
      r.pc = s.pc + 64 ∧ r.halted = false ∧ Answer B t a xs l base r.mem ∧
      (∀ j, base + N ≤ j → r.mem j = s.mem j) ∧
      r.time ≤ s.time + Batch.steps m n N * fee B t s.pc l base N g v ∧
      r.peak ≤ s.peak + 2 * (r.time - s.time) := by
  obtain ⟨u, k, hk, h, answer⟩ := path B t a xs place header data mat target bounded
  obtain ⟨r, law, pc, mem, halt, clock⟩ := h.run_eq s rfl rfl live
  refine ⟨r, k, hk, law, pc, halt, mem.symm ▸ answer, ?_,
    clock.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _), ?_⟩
  · intro j hj
    rw [mem]
    exact h.frame hj
  · exact peak_le_initial_plus_twice_elapsed P k s r well (by rw [law]; simp)

/-- The caller can randomize its data, placement and entire entry state.
The observation times below are the actual per-input return times. -/
structure Call (P : Program) where
  entry : State
  layout : Rows.Layout
  base : ℕ
  head : Fin n → ℤ
  tail : List (Fin n → ℤ)
  g : ℕ
  v : ℕ
  place : Structured.At P entry.pc (Batch.code entry.pc)
  live : entry.halted = false
  well : WellFormed entry
  header : Batch.Header entry.mem layout m n base (head :: tail).length
  data : Batch.Cleared B t entry.mem layout base (head :: tail)
  mat : ∀ i j, (B i j).num.natAbs.size ≤ g
  target : ∀ i, (t i).num.natAbs.size ≤ g
  bounded : ∀ z ∈ head :: tail, ∀ j, bits (z j) ≤ v

theorem success_eq_hit (P : Program) (μ : PMF (Call B t P)) :
    ∃ k : Call B t P → ℕ,
      (∀ q, k q ≤ Batch.steps m n (q.head :: q.tail).length ∧
        ∃ r, run P (k q) q.entry = PMF.pure r ∧ r.pc = q.entry.pc + 64 ∧
          r.halted = false ∧ Answer B t q.head q.tail q.layout q.base r.mem ∧
          r.time ≤ q.entry.time + Batch.steps m n (q.head :: q.tail).length *
            fee B t q.entry.pc q.layout q.base (q.head :: q.tail).length q.g q.v ∧
          r.peak ≤ q.entry.peak + 2 * (r.time - q.entry.time)) ∧
      (μ.bind fun q => (run P (k q) q.entry).map fun r => read n q.layout r.mem).toOuterMeasure
        {z | Closest B t z} =
      μ.toOuterMeasure {q | ∃ z ∈ q.head :: q.tail, Closest B t z} := by
  classical
  have h (q : Call B t P) := embedded B t q.head q.tail q.place q.live q.well q.header
    q.data q.mat q.target q.bounded
  let r (q : Call B t P) := (h q).choose
  let k (q : Call B t P) := (h q).choose_spec.choose
  refine ⟨k, fun q => ?_, ?_⟩
  · obtain ⟨le, law, pc, live, answer, _, cost, peak⟩ := (h q).choose_spec.choose_spec
    exact ⟨le, r q, law, pc, live, answer, cost, peak⟩
  · rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply μ]
    apply tsum_congr
    intro q
    obtain ⟨_, law, _, _, answer, _⟩ := (h q).choose_spec.choose_spec
    change run P (k q) q.entry = PMF.pure (r q) at law
    have hit : Closest B t (read n q.layout (r q).mem) ↔
        ∃ z ∈ q.head :: q.tail, Closest B t z := answer.hit
    simp only [PMF.toOuterMeasure_map_apply, law, PMF.toOuterMeasure_pure_apply,
      Set.mem_preimage, Set.mem_ofPred_eq, hit]
    simp [Set.indicator]

open CVP.FixedMoves

variable (c : Fin n → ℤ) (us : List (Fin n → ℤ))

/-- A batch run on a move table has a physically distinguished zero move. -/
structure MoveAnswer (l : Rows.Layout) (base : ℕ) (r : Memory) : Prop where
  idx : r 3 = ↑(index B t us c)
  score : r 2 = key B t (advance B t us c)
  table : Program.ScoresAt r base (keys B t c us)
  coeff : read n l r = advance B t us c
  choice : Choice B t c us (r 3).toNat (chosen B t us c)
  stop : r 3 = 0 ↔ advance B t us c = c
  descent : r 3 ≠ 0 → squared B t (advance B t us c) < squared B t c
  hit : Closest B t (read n l r) ↔ ∃ z ∈ rows c us, Closest B t z
  baseReg : r 26 = ↑base
  countReg : r 27 = ↑(0 :: us).length

theorem toMove {r : Memory}
    (h : Answer B t (move c 0) (us.map (move c)) l base r) :
    MoveAnswer B t c us l base r := by
  have ix : position B t (move c 0) (us.map (move c)) = index B t us c := by
    rw [position, index, List.map_map]
    rfl
  have win : best B t (move c 0) (us.map (move c)) = advance B t us c := by
    have found := (best_spec B t (move c 0) (us.map (move c))).1
    rw [ix, ← List.map_cons, List.getElem?_map, (chosen_spec B t us c).found] at found
    exact (Option.some.inj found).symm
  have idx := h.idx.trans (congrArg Nat.cast ix)
  have stop : r 3 = 0 ↔ advance B t us c = c := by
    rw [idx, Int.natCast_eq_zero, stationary_iff]
  refine ⟨idx, h.score.trans (congrArg _ win), h.table, h.coeff.trans win, ?_, stop,
    fun hne => advance_strict B t us c (mt stop.mpr hne), h.hit, h.baseReg, ?_⟩
  · rw [idx, Int.toNat_natCast]
    exact chosen_spec B t us c
  · simpa using h.countReg

end CVP.ResidentSelect
