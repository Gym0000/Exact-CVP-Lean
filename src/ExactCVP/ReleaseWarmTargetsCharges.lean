import ExactCVP.ReleaseWarmTargetsPlaced

/-!
# Uniform physical write widths

Bound the bit length of every word actually written, including transients
inside the scalar library. A written value fits in the charge for its own
instruction. A fresh bound will be taken on each row, independently of the
number of completed rows. Unwritten scratch need not fit any width.
-/

namespace CVPRelease.WarmTargets

open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm renaming Program → Host, State → Cpu, run → executeFor,
  addressBits → addrBits, Memory → Mem, bits → wordBits
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec ActualTags

open LinftySVP.Algorithm (bits_add_bound bits_sub_bound bits_mul_bound bits_emod_bound)
open LinftySVP.Algorithm renaming Instr → Opcode, step → transition, instructionCost → charge

variable {P : Host} {s z : Cpu} {k l D : ℕ}

private theorem work (i j : ℕ) : i+j+1 ≤ (i+1)*(j+1) := by
  rw [Nat.mul_succ, Nat.succ_mul]
  omega

private theorem value_cost (op : Opcode) (s : Mem) (pc a : ℕ)
    (hit : writeTarget s op = some a) (det : op ≠ .randBit a) :
    wordBits ((op.exec pc s).2 a) ≤ charge s op := by
  cases op <;> simp only [writeTarget, Option.some.injEq, reduceCtorEq] at hit
  all_goals
    subst a
    simp only [FasterSVP.RAM.Instr.exec, Finsupp.update_apply, ↓reduceIte, charge, FasterSVP.RAM.Instr.cost]
  case randBit => exact (det rfl).elim
  all_goals change FasterSVP.RAM.bits _ ≤ _
  case add d i j =>
    have bound := bits_add_bound (s i) (s j) (L := wordBits (s i)+wordBits (s j))
      (by omega) (by omega)
    unfold wordBits at bound
    omega
  case sub d i j =>
    have bound := bits_sub_bound (s i) (s j) (L := wordBits (s i)+wordBits (s j))
      (by omega) (by omega)
    unfold wordBits at bound
    omega
  case mul d i j =>
    have bound := work (wordBits (s i)) (wordBits (s j))
    have prod := bits_mul_bound (s i) (s j)
    unfold wordBits at prod bound
    omega
  case emod d i j =>
    have bound := work (wordBits (s i)) (wordBits (s j))
    have rem := bits_emod_bound (s i) (s j)
    unfold wordBits at rem bound
    omega
  case ediv d i j =>
    have bound := work (wordBits (s i)) (wordBits (s j))
    have sz : wordBits (s i / s j) ≤ wordBits (s i) :=
      Nat.size_le_size (Int.natAbs_ediv_le_natAbs ..)
    unfold wordBits at sz bound
    omega
  all_goals omega

theorem step_written {op : Opcode} {a : ℕ} (live : s.halted = false)
    (fetch : P[s.pc]? = some op) (hit : writeTarget s.mem op = some a)
    (next : z ∈ (transition P s).support) : s.time + wordBits (z.mem a) ≤ z.time := by
  cases op <;> simp only [transition, FasterSVP.RAM.step, live, Bool.false_eq_true, ite_false,
    fetch] at next
  case randBit d =>
    obtain ⟨bit, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp next
    obtain rfl : d = a := Option.some.inj hit
    have small : wordBits (if bit then (1 : ℤ) else 0) ≤ 1 := by cases bit <;> decide
    simp only [FasterSVP.RAM.State.advance, Finsupp.update_apply, ↓reduceIte, FasterSVP.RAM.Instr.cost]
    omega
  all_goals
    obtain rfl := (PMF.mem_support_pure_iff ..).mp next
    exact Nat.add_le_add_left (value_cost _ s.mem s.pc a hit (by simp)) _

/-- A property of every supported single-step transition of the prefix. -/
def WriteWidths (P : Host) (s : Cpu) (k D : ℕ) : Prop :=
  ∀ i < k, ∀ u ∈ (executeFor P i s).support, u.halted = false →
    ∀ op, P[u.pc]? = some op → ∀ a, writeTarget u.mem op = some a →
      ∀ v ∈ (transition P u).support, wordBits (v.mem a) ≤ D

theorem WriteWidths.of_run (run : executeFor P k s = PMF.pure z)
    (clock : z.time ≤ s.time + D) : WriteWidths P s k D := by
  intro i hi u hu live op fetch a hit v hv
  have earlier := (FasterSVP.RAM.run_mono _ _ _ _ hu).1
  have paid := step_written live fetch hit hv
  have reach : v ∈ (executeFor P (i+1) s).support := by
    rw [LinftySVP.Algorithm.run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨u, hu, by rw [LinftySVP.Algorithm.run_one]; exact hv⟩
  obtain ⟨r, hr⟩ := (executeFor P (k-(i+1)) v).support_nonempty
  have later := (FasterSVP.RAM.run_mono _ _ _ _ hr).1
  have member : r ∈ (executeFor P k s).support := by
    rw [← Nat.add_sub_of_le (show i+1 ≤ k from hi), LinftySVP.Algorithm.run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨v, reach, hr⟩
  rw [run, PMF.mem_support_pure_iff] at member
  subst r
  omega

theorem WriteWidths.join (run : executeFor P k s = PMF.pure z) (h : WriteWidths P s k D)
    (tail : WriteWidths P z l D) : WriteWidths P s (k+l) D := by
  intro i hi u hu
  by_cases early : i < k
  · exact h i early u hu
  rw [show i = k+(i-k) by omega, LinftySVP.Algorithm.run_add, run, PMF.pure_bind] at hu
  exact tail (i-k) (by omega) u hu

#print axioms step_written
#print axioms WriteWidths.of_run

end CVPRelease.WarmTargets
