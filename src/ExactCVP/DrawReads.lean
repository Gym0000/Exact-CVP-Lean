import ExactCVP.Base
import ExactCVP.DrawLoop
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

/-- A fragment that always returns live, even in isolation with halt padding,
    can only fetch its own instructions before its exact return time. -/
theorem draw_local_fetch {P code : Program} {s : State} {ticks : ℕ}
    (placed : At P s.pc code)
    (returns : ∀ Q : Program, At Q s.pc code →
      ∀ z ∈ (run Q ticks s).support, z.halted = false)
    {j : ℕ} (hj : j < ticks) {u : State} (hu : u ∈ (run P j s).support)
    {i : Instr} (fetch : P[u.pc]? = some i) : i ∈ code := by
  let Q := List.replicate s.pc (.halt : Instr) ++ code
  have atQ : At Q s.pc code := by
    intro d _
    simp [Q, List.getElem?_append_right
      (show (List.replicate s.pc (.halt : Instr)).length ≤ s.pc+d by simp)]
  have alive {k : ℕ} (hk : k ≤ ticks) {x : State} (hx : x ∈ (run Q k s).support) :
      x.halted = false := by
    by_contra h
    have ht : x.halted = true := Bool.eq_true_of_not_eq_false h
    apply h
    apply returns Q atQ
    rw [← Nat.add_sub_of_le hk, run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨x, hx, by rw [run_halted _ _ _ ht]; simp⟩
  have inside {k : ℕ} (hk : k < ticks) {x : State} (hx : x ∈ (run Q k s).support) :
      ∃ d < code.length, x.pc = s.pc+d := by
    obtain ⟨y, hy⟩ := (step Q x).support_nonempty
    have on := alive hk.le hx
    have on' : y.halted = false := by
      apply alive (show k+1 ≤ ticks from hk)
      rw [run_add]
      exact (PMF.mem_support_bind_iff ..).mpr ⟨x, hx, by rw [run_one]; exact hy⟩
    by_cases low : x.pc < s.pc
    · have stop : Q[x.pc]? = some .halt := by
        simp [Q, List.getElem?_append_left (l₂ := code)
          (by simpa using low : x.pc < (List.replicate s.pc (.halt : Instr)).length), low]
      rw [step_halt _ _ on stop] at hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      cases on'
    · refine ⟨x.pc-s.pc, ?_, by omega⟩
      by_contra! far
      have none : Q[x.pc]? = none := List.getElem?_eq_none (by simp [Q]; omega)
      simp only [FasterSVP.RAM.step, on, Bool.false_eq_true, ite_false, none] at hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      cases on'
  have shadow {k : ℕ} (hk : k ≤ ticks) {x : State} (hx : x ∈ (run P k s).support) :
      x ∈ (run Q k s).support := by
    induction k generalizing x with
    | zero => exact hx
    | succ k ih =>
      rw [run_add] at hx ⊢
      obtain ⟨v, hv, hvx⟩ := (PMF.mem_support_bind_iff ..).mp hx
      have qv := ih (by omega) hv
      obtain ⟨d, hd, pc⟩ := inside hk qv
      have same : P[v.pc]? = Q[v.pc]? := by
        rw [pc, placed d hd, atQ d hd]
      have stepEq : step P v = step Q v := by simp only [FasterSVP.RAM.step, same]
      refine (PMF.mem_support_bind_iff ..).mpr ⟨v, qv, ?_⟩
      simpa only [run_one, stepEq] using hvx
  obtain ⟨d, hd, pc⟩ := inside hj (shadow hj.le hu)
  rw [pc, placed d hd] at fetch
  exact List.mem_of_getElem? fetch

/-- The thirteen actual instructions at an arbitrary base program counter. -/
theorem draw_image (pc : ℕ) :
    fragment ctl (lowered drawCode) pc =
    [.const 20 1, .sub 21 208 206, .sub 22 208 21,
     .jmpPos 21 (pc+6), .const 256 1, .jmpPos 256 (pc+13),
     .randBit 23, .add 23 23 20, .store 22 23, .add 22 22 20, .sub 21 21 20,
     .const 256 1, .jmpPos 256 (pc+3)] := rfl

/-- In particular a store costs only its pointer and source operands. There
    is no load and no dependence of any operand on the old output buffer. -/
theorem draw_opcode {pc ep L : ℕ} {i : Instr}
    (hi : i ∈ fragment ctl (lowered drawCode) pc) (high : 257 < ep)
    {m u : Memory} (eq : SameOutside (rg ep L) m u) :
    (∀ a b, i ≠ .load a b) ∧ operands u i = operands m i ∧
    writeTarget u i = writeTarget m i ∧ instructionCost u i = instructionCost m i := by
  have reg (a : ℕ) (ha : a ≤ 256) : u a = m a := eq a (by rw [mem_rg]; omega)
  rw [draw_image] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [operands, writeTarget, instructionCost, FasterSVP.RAM.Instr.cost,
      reg 20 (by decide), reg 21 (by decide), reg 22 (by decide), reg 23 (by decide),
      reg 206 (by decide), reg 208 (by decide), reg 256 (by decide)]

end Pilot.B
