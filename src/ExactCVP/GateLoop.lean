import ExactCVP.Base
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

/-- The two output cells and the scratch bank, including the compiler control cell. -/
abbrev countWrites : Finset ℕ := temps ∪ rg 214 2

theorem count_ctl_mem : ctl ∈ countWrites := Finset.mem_union_left _ ctl_mem_temps

/-- Set up the constant one, accumulator, and number of buckets left. -/
def countInit : Text := block
  [.const r[20] 1, .const r[214] 0, .add r[21] r[204] r[214]]

/-- Start at the last bucket. The decremented counter is the index for both loads. -/
def countStep : Text := block
  [.sub r[21] r[21] r[20], .add r[22] r[211] r[21], .add r[23] r[212] r[21],
   .load r[22] r[22], .load r[23] r[23], .mul r[22] r[22] r[23],
   .add r[214] r[214] r[22]]

def countScan : Text := .seq countInit (.whilePos r[21] countStep)

theorem countInit_run {w : Window} {m : Memory} {C : ℕ}
    (room : 256 < w.hi) (hc : C ≤ w.hi) (reg : m 204 = (C : ℤ)) :
    Runs w countInit m 3 countWrites
      (fun s => s 20 = 1 ∧ s 21 = (C : ℤ) ∧ s 214 = 0) := by
  have one : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have wc : addressBits C ≤ (w.env 0).width := address_word hc
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, reg, one, wc, show bits (0 : ℤ) = 0 from rfl]
    omega
  · simp [writesIn, Named.Op.lower, Op.writeAddress, countWrites]
  · simp [evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, reg]

/-- One physical round, with independent arbitrary histogram words and incoming sum. -/
theorem countStep_run {w : Window} {m : Memory} {h j c x y acc : ℕ}
    (lh : 257 < h) (lj : 257 < j) (hh : h+c < w.hi) (hj : j+c < w.hi)
    (hx : x ≤ w.hi) (hy : y ≤ w.hi) (prod : x*y ≤ w.hi) (ha : acc ≤ w.hi)
    (one : m 20 = 1) (idx : m 21 = ((c+1 : ℕ) : ℤ))
    (ph : m 211 = (h : ℤ)) (pj : m 212 = (j : ℤ)) (sum : m 214 = (acc : ℤ))
    (readH : m (h+c) = (x : ℤ)) (readJ : m (j+c) = (y : ℤ)) :
    Runs w countStep m 7 countWrites
      (fun s => s 20 = 1 ∧ s 21 = (c : ℤ) ∧ s 214 = ((acc + x*y : ℕ) : ℤ)) := by
  have wone : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have wi : bits ((c : ℤ) + 1) ≤ (w.env 0).width := by
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add]
    exact address_word (by omega)
  have wc : addressBits c ≤ (w.env 0).width := address_word (by omega)
  have wh : addressBits h ≤ (w.env 0).width := address_word (by omega)
  have wj : addressBits j ≤ (w.env 0).width := address_word (by omega)
  have whc : bits ((h : ℤ) + c) ≤ (w.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hh.le
  have wjc : bits ((j : ℤ) + c) ≤ (w.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hj.le
  have wx : addressBits x ≤ (w.env 0).width := address_word hx
  have wy : addressBits y ≤ (w.env 0).width := address_word hy
  have wp : bits ((x : ℤ) * y) ≤ (w.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word prod
  have wa : addressBits acc ≤ (w.env 0).width := address_word ha
  have heff : ((h : ℤ) + c).toNat = h+c := by omega
  have jeff : ((j : ℤ) + c).toNat = j+c := by omega
  have h21 : h+c ≠ 21 := by omega
  have h22 : h+c ≠ 22 := by omega
  have h23 : h+c ≠ 23 := by omega
  have j21 : j+c ≠ 21 := by omega
  have j22 : j+c ≠ 22 := by omega
  have j23 : j+c ≠ 23 := by omega
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, one, idx, ph, pj, sum, heff, jeff, h21, h22, h23,
      j21, j22, j23, readH, readJ, wone, wi, wc, wh, wj, whc, wjc, wx, wy, wp, wa]
    omega
  · simp [writesIn, Named.Op.lower, Op.writeAddress, countWrites]
  · simp [evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, one, idx, ph, pj,
      sum, heff, jeff, h21, h22, h23, j21, j22, j23, readH, readJ]

private theorem count_ids_le {u : ℕ} (f : Fin u → ℕ) (c : ℕ) :
    (ids f c).length ≤ u := by
  unfold ids
  exact (List.length_filter_le _ _).trans (by simp)

private theorem count_selected_le {u : ℕ} (C : ℕ) (f : Fin u → ℕ) (xs : List (Fin u)) :
    ∑ c ∈ Finset.range C, (xs.filter fun i => f i == c).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have splitHead (c : ℕ) : ((i :: xs).filter fun t => f t == c).length =
        (xs.filter fun t => f t == c).length + if f i = c then 1 else 0 := by
      by_cases eq : f i = c <;> simp [eq]
    simp only [splitHead, Finset.sum_add_distrib, List.length_cons]
    apply Nat.add_le_add ih
    rw [Finset.sum_ite_eq]
    split <;> decide

/-- Each index of f contributes to at most one bucket, even if some keys exceed C. -/
theorem count_cost_bound {u : ℕ} (C : ℕ) (f g : Fin u → ℕ) : cost C f g ≤ u*u := by
  have total : ∑ c ∈ Finset.range C, (ids f c).length ≤ u := by
    simpa [ids] using count_selected_le C f (List.finRange u)
  calc
    cost C f g ≤ ∑ c ∈ Finset.range C, (ids f c).length * u :=
      Finset.sum_le_sum fun c _ => Nat.mul_le_mul_left _ (count_ids_le g c)
    _ = (∑ c ∈ Finset.range C, (ids f c).length) * u := (Finset.sum_mul ..).symm
    _ ≤ u*u := Nat.mul_le_mul_right _ total

private theorem count_cost_mono {u c C : ℕ} (f g : Fin u → ℕ) (le : c ≤ C) :
    cost c f g ≤ cost C f g :=
  Finset.sum_le_sum_of_subset (Finset.range_mono le)

private theorem count_cost_succ {u : ℕ} (f g : Fin u → ℕ) (c : ℕ) :
    cost (c+1) f g = cost c f g + (ids f c).length * (ids g c).length := by
  unfold cost
  rw [Finset.sum_range_succ]

/-- With c buckets remaining, precisely the terms with indices at least c have been added. -/
private def countInv {u : ℕ} (m : Memory) (C : ℕ) (f g : Fin u → ℕ) (c : ℕ) (s : Memory) :
    Prop :=
  SameOutside countWrites m s ∧ s 20 = 1 ∧ s 21 = (c : ℤ) ∧
    s 214 = ((cost C f g - cost c f g : ℕ) : ℤ)

private theorem countInv_ctrl {u C c : ℕ} {m s : Memory} {f g : Fin u → ℕ}
    (inv : countInv m C f g c s) : countInv m C f g c (s.update ctl 1) := by
  refine ⟨inv.1.update count_ctl_mem 1, ?_⟩
  simpa [Finsupp.update_apply, show ctl = 256 from rfl] using inv.2

private theorem countInv_step {w : Window} {m s : Memory} {u C h j c : ℕ} {f g : Fin u → ℕ}
    (lh : 257 < h) (lj : 257 < j) (hh : h+C ≤ w.hi) (hj : j+C ≤ w.hi)
    (hu : u ≤ w.hi) (total : cost C f g ≤ w.hi)
    (ph : m 211 = (h : ℤ)) (pj : m 212 = (j : ℤ)) (hf : Hist m h C f) (hg : Hist m j C g)
    (hc : c < C) (inv : countInv m C f g (c+1) s) :
    Runs w countStep s 7 countWrites (countInv m C f g c) := by
  obtain ⟨fr, one, idx, sum⟩ := inv
  have first := (fr 211 (by simp [countWrites])).trans ph
  have second := (fr 212 (by simp [countWrites])).trans pj
  have intact (p : ℕ) (hp : 257 < p) : s (p+c) = m (p+c) := by
    apply fr
    simp only [countWrites, Finset.mem_union, mem_temps, mem_rg]
    omega
  have readH := (intact h lh).trans (hf c hc)
  have readJ := (intact j lj).trans (hg c hc)
  have part : cost (c+1) f g ≤ cost C f g := count_cost_mono f g hc
  have add := count_cost_succ f g c
  have prod : (ids f c).length * (ids g c).length ≤ w.hi := by omega
  have ha : cost C f g - cost (c+1) f g ≤ w.hi := by omega
  have step := countStep_run lh lj (by omega : h+c < w.hi) (by omega : j+c < w.hi)
    ((count_ids_le f c).trans hu) ((count_ids_le g c).trans hu) prod ha
    one idx first second sum readH readJ
  apply step.result
  rintro t frame ⟨a, b, d⟩
  refine ⟨fr.trans frame, a, b, ?_⟩
  rw [d, show cost C f g - cost (c+1) f g + (ids f c).length * (ids g c).length =
    cost C f g - cost c f g by omega]

/-- The scan only needs the two histogram ranges. The counter may even start at zero. -/
theorem countScan_run {w : Window} {m : Memory} {u C h j : ℕ} {f g : Fin u → ℕ}
    (lh : 257 < h) (lj : 257 < j) (hh : h+C ≤ w.hi) (hj : j+C ≤ w.hi)
    (hu : u ≤ w.hi) (total : cost C f g ≤ w.hi)
    (reg : m 204 = (C : ℤ)) (ph : m 211 = (h : ℤ)) (pj : m 212 = (j : ℤ))
    (hf : Hist m h C f) (hg : Hist m j C g) :
    Runs w countScan m (3+(C*(7+3)+3)) countWrites
      (fun s => s 214 = (cost C f g : ℤ)) := by
  have room : 256 < w.hi := by omega
  have hc : C ≤ w.hi := by omega
  apply (countInit_run room hc reg).seq_same
  rintro s fr ⟨one, idx, zero⟩
  have init : countInv m C f g C s :=
    ⟨fr, one, idx, by simp [zero]⟩
  have loop := Runs.countdown (r := r[21]) (body := countStep) (ticks := 7)
    (I := countInv m C f g) room count_ctl_mem hc init
    (fun _ _ inv => inv.2.2.1) (fun _ _ inv => countInv_ctrl inv)
    (fun _ _ lt inv => countInv_step lh lj hh hj hu total ph pj hf hg lt inv)
  exact loop.result (fun _ _ inv => by simpa [cost] using inv.2.2.2)

end Pilot.B
