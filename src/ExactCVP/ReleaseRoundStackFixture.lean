import ExactCVP.ReleaseRoundStackLibrary

/-! # A placed test worker that destroys the caller's bank and argument registers -/

namespace CVPRelease.RoundStack.Boundary

open LinftySVP.Algorithm (Program State Memory run run_add)
open LinftySVP.Algorithm.Structured (Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TurnStack (win image)
open scoped RSA.Machine.Primitives

def erased := bank ++ [r[152], r[153], r[154], r[155], r[156], r[157], r[209], r[212]]
def clear : List Transfers.Link := erased.map (fun j => (j, r[20]))
def emit : Ops :=
  [.const r[217] 303, .const r[225] 304, .const r[21] (-41), .store r[217] r[21]]
def touched : Finset ℕ := {21,217,225,303}
def answer : Spec.Coeff 1 := fun _ => -41
def body (pc : ℕ) := Transfers.program clear pc ++ image emit

theorem destinations : clear.map Transfers.dest = erased.map Fin.val := by
  rw [clear, List.map_map]
  rfl

theorem legal : Transfers.valid clear := by
  rw [Transfers.valid, destinations]
  have away : 20 ∉ erased.map Fin.val := by decide
  refine ⟨away, by decide, ?_⟩
  intro x hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  exact away

theorem length (pc : ℕ) : (body pc).length = 50 := by
  rw [body, List.length_append, Transfers.length, TurnStack.length]
  rfl

variable {u : Memory} {P : Program} {a : State}

theorem emit_checked (u : Memory) :
    ∃ v, Spill.Checked (win 304 10) emit u v touched ∧
      v 217 = 303 ∧ v 225 = 304 ∧ v 303 = -41 := by
  refine ⟨_, ⟨?_, ?_, rfl⟩, ?_⟩
  · simp [emit, safeBlock, safeOp, lower, Op.instruction, Op.eval, Finsupp.update_apply,
      memoryAddresses, operands, win]
    decide
  · simp [emit, writesIn, lower, Op.writeAddress, Op.eval, Finsupp.update_apply, touched]
  · simp [emit, evalBlock, lower, Op.eval, Finsupp.update_apply]

theorem worker (entry : TurnStack.Entry 303 a.mem) (live : a.halted = false)
    (here : Guest.Placed P a.pc (body a.pc)) :
    ∃ z, run P 50 a = PMF.pure z ∧ Output body a 303 304 6 answer z ∧
      z.mem 217 = 303 ∧ z.mem 225 = 304 ∧ z.mem 303 = -41 ∧
      (∀ i ∈ erased.map Fin.val, z.mem i = 0) ∧
      z.time ≤ a.time + (Transfers.price clear 0 + TurnStack.cost 304 10 4) := by
  have small : Transfers.bounded clear 0 a.mem := by
    intro x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    exact le_refl 0
  unfold body at here
  obtain ⟨b, first, step, zero⟩ := Transfers.execute legal small live (Compile.placed_left here)
  have last := Compile.placed_right here
  rw [Transfers.length, ← first.next] at last
  obtain ⟨v, checked, ptr, free, data⟩ := emit_checked b.mem
  obtain ⟨z, paid, eq⟩ := TurnStack.placed checked first.live last
  subst v
  have erased_low (i : ℕ) (hi : i ∈ erased.map Fin.val) :
      i ≠ 21 ∧ i ≠ 217 ∧ i ≠ 225 ∧ i < 256 := by
    refine ⟨fun h => (by decide : 21 ∉ erased.map Fin.val) (h ▸ hi),
      fun h => (by decide : 217 ∉ erased.map Fin.val) (h ▸ hi),
      fun h => (by decide : 225 ∉ erased.map Fin.val) (h ▸ hi), ?_⟩
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hi
    exact r.isLt
  have high (i : ℕ) (lo : 257 ≤ i) (ne : i ≠ 303) : z.mem i = a.mem i := by
    refine (paid.frame _ (by simp [touched]; omega)).trans (first.frame _ ?_)
    rw [Transfers.touched, Transfers.writes, destinations, Finset.mem_insert, List.mem_toFinset]
    exact not_or.mpr ⟨by omega, fun hi => (show i < 256 from (erased_low i hi).2.2.2).not_ge
      (by omega)⟩
  refine ⟨z, ?_, ⟨⟨high 257 le_rfl (by decide), fun i lo hi => high i (by omega) (by omega)⟩,
    paid.live, ?_, 303, 304, ptr, free, by decide, le_rfl, ?_, ?_⟩, ptr, free, data, ?_,
    (step.join paid.localRun).time⟩
  · change run P (clear.length+1 + emit.length) a = _
    rw [run_add, first.run_eq, PMF.pure_bind, paid.run_eq]
  · rw [paid.next, first.next, length]
    rfl
  · exact fun i hi => (high i (by omega) (by omega)).trans (entry.clean _ (by omega))
  · refine ⟨by decide, by decide, ?_, fun _ => (by decide :
      LinftySVP.Algorithm.bits (-41) ≤ 6)⟩
    intro i
    fin_cases i
    exact data
  · intro i hi
    have := erased_low i hi
    rw [paid.frame _ (by simp only [touched, Finset.mem_insert, Finset.mem_singleton]; omega)]
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
    exact zero (r, r[20]) (List.mem_map_of_mem hr)

#print axioms body
#print axioms emit
#print axioms legal
#print axioms emit_checked
#print axioms worker

end CVPRelease.RoundStack.Boundary
