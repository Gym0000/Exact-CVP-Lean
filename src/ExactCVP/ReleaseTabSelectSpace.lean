import ExactCVP.ReleaseTabSelectRun

/-! Prefix write footprints. The two dense regions end at the actual
distinct count and the actual returned count respectively. -/

namespace CVPRelease.TabSelect

open LinftySVP.Algorithm (Memory Program State run addressBits bits bits_mul_bound)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable TableAt RowAt)
open TableRows (distinct select score margin)

def earlyRegs : Finset ℕ := rg 20 10 ∪ rg 200 7 ∪ {213, 218, 219, 256}

def residentRegs : Finset ℕ :=
  prepareWrites ∪ (ScoreRAM.lowWrites ∪ (marginWrites ∪ (TrimRAM.regs ∪ TrimRAM.copyRegs)))

def regs := earlyRegs ∪ residentRegs

theorem early_low {a : ℕ} (ha : a ∈ earlyRegs) : a ≤ 256 := by
  simp only [earlyRegs, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton] at ha
  omega

theorem resident_low {a : ℕ} (ha : a ∈ residentRegs) : a ≤ 220 ∨ a = 256 := by
  rcases Finset.mem_union.mp ha with pre | other
  · have := prepare_low pre
    omega
  simp only [Finset.mem_union, ScoreRAM.mem_lowWrites, marginWrites, TrimRAM.mem_regs,
    TrimRAM.mem_copyRegs, Finset.mem_insert, Finset.mem_singleton] at other
  omega

theorem regs_low {a : ℕ} (ha : a ∈ regs) : a ≤ 256 := by
  rcases Finset.mem_union.mp ha with ha | ha
  · exact early_low ha
  · have := resident_low ha
    omega

theorem resident_card : residentRegs.card = 48 := by decide +kernel
theorem regs_card : regs.card = 51 := by decide +kernel

variable {B : Buffers} {u n k r : ℕ}

theorem dedup_writes_eq (B : Buffers) (u n k : ℕ) :
    dedupWrites B u n k =
      earlyRegs ∪ DistinctRows.workspace B.rows u ∪ rg B.rows.dest (k*n) := by
  ext a
  simp only [dedupWrites, earlyRegs, Finset.mem_union, DedupPayload.mem_widthWrites,
    DistinctRows.mem_writes, Finset.mem_insert, Finset.mem_singleton, mem_rg,
    DistinctRows.mem_workspace]
  omega

theorem resident_writes_eq (B : Buffers) (k n r : ℕ) :
    residentWrites B k n r =
      residentRegs ∪ rg B.scores k ∪ rg B.ids k ∪ rg B.out (r*n) := by
  unfold residentWrites residentRegs ScoreRAM.tableWrites filterWrites TrimRAM.gatherWrites
  ac_rfl

theorem footprint_eq (B : Buffers) (u n k r : ℕ) :
    footprint B u n k r =
      regs ∪ DistinctRows.workspace B.rows u ∪ rg B.rows.dest (k*n) ∪
        rg B.scores k ∪ rg B.ids k ∪ rg B.out (r*n) := by
  rw [footprint, dedup_writes_eq, resident_writes_eq, regs]
  ac_rfl

theorem card_add (E : Finset ℕ) (b d : ℕ) : (E ∪ rg b d).card ≤ E.card + d := by
  simpa only [rg, Nat.card_Ico, Nat.add_sub_cancel_left] using Finset.card_union_le E (rg b d)

theorem resident_space (B : Buffers) (k n r : ℕ) :
    (residentWrites B k n r).card ≤ 48 + 2*k + r*n := by
  rw [resident_writes_eq]
  have := card_add residentRegs B.scores k
  have := card_add (residentRegs ∪ rg B.scores k) B.ids k
  have := card_add (residentRegs ∪ rg B.scores k ∪ rg B.ids k) B.out (r*n)
  have := resident_card
  omega

theorem footprint_bound (B : Buffers) (u n k r : ℕ) :
    (footprint B u n k r).card ≤ 51 + 3*u + k*n + 2*k + r*n := by
  have work : (DistinctRows.workspace B.rows u).card ≤ 3*u := by
    unfold DistinctRows.workspace
    have h := card_add (rg B.rows.keys u) B.rows.marks u
    have z : (rg B.rows.keys u).card = u := by simp [rg]
    have := card_add (rg B.rows.keys u ∪ rg B.rows.marks u) B.rows.ids u
    omega
  have first := Finset.card_union_le regs (DistinctRows.workspace B.rows u)
  rw [footprint_eq]
  apply (card_add ..).trans
  apply Nat.add_le_add_right
  rw [show 2*k = k+k from two_mul k, ← Nat.add_assoc]
  apply (card_add ..).trans
  apply Nat.add_le_add_right
  apply (card_add ..).trans
  apply Nat.add_le_add_right
  apply (card_add ..).trans
  exact Nat.add_le_add_right (first.trans (Nat.add_le_add regs_card.le work)) _

theorem space (hk : k ≤ u) (hr : r ≤ u) :
    (footprint B u n k r).card ≤ 51 + u*(2*n+5) := by
  apply (footprint_bound ..).trans
  have := Nat.mul_le_mul_right n hk
  have := Nat.mul_le_mul_right n hr
  rw [Nat.mul_add, Nat.mul_left_comm u 2, Nat.mul_comm u 5]
  omega

/-- If a high word is outside the six short regions, no reachable prefix
can change it. This formulation also covers overlaps between the passes. -/
theorem high_frame {s v : Memory} (fr : SameOutside (footprint B u n k r) s v)
    {a : ℕ} (high : 256 < a) (dedup : a ∉ DistinctRows.workspace B.rows u)
    (dense : a ∉ rg B.rows.dest (k*n)) (scores : a ∉ rg B.scores k)
    (ids : a ∉ rg B.ids k) (output : a ∉ rg B.out (r*n)) : v a = s a := by
  have low : a ∉ regs := fun mem => high.not_ge (regs_low mem)
  apply fr
  simp only [footprint_eq, Finset.mem_union, low, dedup, dense, scores, ids, output,
    or_false, not_false_eq_true]

#print axioms resident_space
#print axioms footprint_bound
#print axioms space
#print axioms high_frame

end CVPRelease.TabSelect
