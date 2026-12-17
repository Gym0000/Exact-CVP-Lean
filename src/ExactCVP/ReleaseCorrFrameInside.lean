import ExactCVP.ReleaseCorrFrameMemory

/-!
# Confinement and access to wide words

A store does not read the previous word. Its exclusion comes from the
proved write prefix. In contrast a load must pay for the loaded value.
-/

namespace CVPRelease.CorrFrame

open LinftySVP.Algorithm (Memory State Instr Program run bits)
open LinftySVP.Algorithm.Structured (At)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)
open LinftySVP.Layered (memoryAddresses operands AtSteps)
open CVPBase.Distance.Rows (Layout)
open Correction (caller code part bankOK Leg price width)

variable {P : Program} {s z y : State} {k j e d f : ℕ}

def Within (P : Program) (s : State) (k e len : ℕ) : Prop :=
  ∀ j < k, ∀ v ∈ (run P j s).support, e ≤ v.pc ∧ v.pc < e+len ∧ v.halted = false

private theorem Within.join (first : Within P s k e d) (law : run P k s = PMF.pure z)
    (second : Within P z j (e+d) f) : Within P s (k+j) e (d+f) := by
  intro i hi v hv
  by_cases early : i < k
  · obtain ⟨lo, hi', go⟩ := first i early v hv
    exact ⟨lo, by omega, go⟩
  · rw [show i = k+(i-k) by omega, Input.continue_run law] at hv
    obtain ⟨lo, hi', go⟩ := second _ (by omega) v hv
    exact ⟨by omega, by omega, go⟩

/-- Only the first three fetches are needed to locate the fourth. -/
theorem transfer_within {load : Bool} {off : ℕ}
    (place : At P s.pc (part load off)) (live : s.halted = false) (lim : k ≤ 4) :
    Within P s k s.pc 4 := by
  intro j hj y hy
  suffices y.pc = s.pc+j ∧ y.halted = false from ⟨by omega, by omega, this.2⟩
  induction j generalizing y with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact ⟨rfl, live⟩
  | succ j ih =>
    rw [LinftySVP.Algorithm.run_add] at hy
    obtain ⟨v, hv, step⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    obtain ⟨pc, running⟩ := ih (by omega) v hv
    have get : ∃ i : Instr, P[v.pc]? = some i ∧ i ≠ .halt ∧ (∀ b, i ≠ .randBit b) ∧
        (i.exec v.pc v.mem).1 = v.pc+1 := by
      rw [pc]
      rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl
      · exact ⟨.add 4 26 27, place 0 (by simp [part]), by simp, by simp, rfl⟩
      · exact ⟨.const 5 ↑off, place 1 (by simp [part]), by simp, by simp, rfl⟩
      · exact ⟨.add 4 4 5, place 2 (by simp [part]), by simp, by simp, rfl⟩
    obtain ⟨op, fetch, nh, nr, advance⟩ := get
    rw [LinftySVP.Algorithm.run_one, LinftySVP.Algorithm.step_deterministic P v op
      running fetch nh nr, PMF.mem_support_pure_iff] at step
    subst y
    exact ⟨advance.trans (by omega), rfl⟩

theorem caller_bank (e : ℕ) : (caller e).all bankOK = true := by
  simp [caller, Correction.once, part, bankOK, Correction.code_bank]

/-- Neither a direct operand nor an indirect access occurs in the gap. -/
def Avoids (base : ℕ) (u : Memory) (i : Instr) : Prop :=
  ∀ a ∈ memoryAddresses u i, a ∉ Finset.Ico 30 base

private theorem wide_miss {a W : ℕ} {u : Memory} {i : Instr}
    (bank : bankOK i = true) (high : 30 ≤ a)
    (safe : writeTarget u i ≠ some a) (large : W < bits (u a))
    (paid : ∀ x ∈ operands u i, bits x ≤ W) : a ∉ memoryAddresses u i := by
  cases i with
  | load d p =>
    have ne : (u p).toNat ≠ a := by
      intro eq
      exact large.not_ge (paid _ (by simp [operands, eq]))
    simp [bankOK] at bank
    simp [memoryAddresses]
    omega
  | store p d =>
    simp [writeTarget] at safe
    simp [bankOK] at bank
    simp [memoryAddresses]
    omega
  | halt | randBit => simp [bankOK] at bank
  | _ => simp [bankOK] at bank; simp [memoryAddresses]; omega

variable {m n base cp up cap D g v A : ℕ} {l : Layout}
    {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c : Fin n → ℤ}
    {us : List (Fin n → ℤ)}

namespace Framed

variable (r : Framed P s B t c us l base cp up cap k z D g v A)
include r

theorem inside (place : At P s.pc (caller s.pc)) : Within P s k s.pc 132 := by
  have live := (r.during (Nat.zero_le k) (y := s) (by exact (PMF.mem_support_pure_iff s s).mpr rfl)).1
  obtain ⟨a, x, b, y, d, w, f, rfl, save, refill, body, restore⟩ := r.segments
  have first := transfer_within place.left.left live save.ticks
  have fillAt : At P x.pc (part false 8) := by
    rw [save.pc]; exact place.left.right.left
  have lastAt : At P w.pc (part true 9) := by
    rw [body.pc, refill.pc, save.pc]
    have last := place.right
    rw [List.length_append, Correction.once_length] at last
    exact last
  have fill := transfer_within fillAt save.live refill.ticks
  have mid : Within P y d y.pc 120 := body.inside
  have last := transfer_within lastAt body.live restore.ticks
  rw [save.pc] at fill
  rw [refill.pc, save.pc] at mid
  rw [body.pc, refill.pc, save.pc] at last
  rw [Nat.add_assoc, Nat.add_assoc]
  exact first.join save.span.run (fill.join refill.span.run (mid.join body.law last))

theorem fetch (place : At P s.pc (caller s.pc)) (hj : j < k)
    (hy : y ∈ (run P j s).support) :
    ∃ i, P[y.pc]? = some i ∧ bankOK i = true ∧ i ≠ .halt ∧ ∀ b, i ≠ .randBit b := by
  obtain ⟨lo, hi, _⟩ := r.inside place j hj y hy
  obtain ⟨p, pc⟩ := Nat.exists_eq_add_of_le lo
  have lt : p < (caller s.pc).length := by rw [Correction.caller_length]; omega
  let i := (caller s.pc)[p]
  have bank := List.all_eq_true.mp (caller_bank s.pc) i (List.getElem_mem lt)
  refine ⟨i, by rw [pc, place p lt]; exact List.getElem?_eq_getElem lt, bank, ?_⟩
  generalize i = op at bank ⊢
  exact ⟨by rintro rfl; contradiction, fun _ => by rintro rfl; contradiction⟩

theorem avoids_of_wide (place : At P s.pc (caller s.pc))
    (large : ∀ i ∈ Finset.Ico 30 base, 4*price (width m n cap g v A) < bits (s.mem i)) :
    AtSteps P k s (Avoids base) := by
  intro j hj y hy live op get i read inside
  obtain ⟨_, fetch, bank, _⟩ := r.fetch place hj hy
  rw [get, Option.some.injEq] at fetch
  subst op
  obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp inside
  have wide := large i inside
  rw [← r.gap hj.le hy i lo hi] at wide
  have safe := gap_outside r.next lo hi
  exact wide_miss bank lo (fun hit => safe (r.writePrefix j hj y hy live _ get i hit))
    wide (r.operands j hj y hy live _ get).2 read

end Framed
end CVPRelease.CorrFrame

#print axioms CVPRelease.CorrFrame.Framed.inside
#print axioms CVPRelease.CorrFrame.Framed.avoids_of_wide
