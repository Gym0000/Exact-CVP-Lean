import ExactCVP.ReleaseGridRAMRelocate

/-! # Magnitude bounds at every actual write, including transient words -/

namespace CVPRelease.GridRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

open LinftySVP.Algorithm (Instr step run_one deterministicState bits_mul_bound bits_add_bound
  bits_sub_bound bits_emod_bound)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget step_outside)
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open Chunks (indirect)
open Edge (Log)

variable {W : Window} {s u : Memory} {P : Program} {x y v w : State}
  {k j a h b m n p d : ℕ} {i : Instr} {log : Log} {A : Basis m n}

theorem result_bits (ok : ordinary i = true) (safe : InstructionBounds h b v.mem i)
    (io : ∀ e, indirect v.mem (some i) = some e → transferFits b e)
    (hit : writeTarget v.mem i = some a) :
    bits ((deterministicState v i).mem a) ≤ 2*b+1 := by
  cases i <;> simp only [writeTarget, Option.some.injEq, reduceCtorEq] at hit
  all_goals subst a
  all_goals simp only [deterministicState, FasterSVP.RAM.State.advance,
    FasterSVP.RAM.Instr.exec, Finsupp.update_apply, ↓reduceIte]
  case const => exact safe.2.trans (by omega)
  case add => exact (bits_add_bound _ _ safe.2.2.2.1 safe.2.2.2.2).trans (by omega)
  case sub => exact (bits_sub_bound _ _ safe.2.2.2.1 safe.2.2.2.2).trans (by omega)
  case mul =>
    exact (bits_mul_bound _ _).trans ((Nat.add_le_add safe.2.2.2.1 safe.2.2.2.2).trans (by omega))
  case ediv => exact (Setup.div_bits _ _).trans (safe.2.2.2.1.trans (by omega))
  case emod =>
    exact (bits_emod_bound _ _).trans ((Nat.add_le_add safe.2.2.2.1 safe.2.2.2.2).trans (by omega))
  case load r =>
    have word : bits (v.mem (v.mem r).toNat) ≤ b := io _ rfl
    exact word.trans (by omega)
  case store _ r =>
    have word : bits (v.mem r) ≤ b := io _ rfl
    exact word.trans (by omega)
  case randBit => contradiction

/-- This assertion includes writes whose value coincides with the old value.
There is no bound on uninspected contents of a caller's workspace. -/
def WriteBound (P : Program) (x : State) (k b : ℕ) : Prop :=
  ∀ j < k, ∀ v ∈ (run P j x).support, ∀ i, P[v.pc]? = some i →
    ∀ a, writeTarget v.mem i = some a → ∀ w ∈ (step P v).support, bits (w.mem a) ≤ b

theorem WriteBound.changed (bound : WriteBound P x k b) (le : j ≤ k)
    (hv : v ∈ (run P j x).support) (a : ℕ) :
    v.mem a = x.mem a ∨ bits (v.mem a) ≤ b := by
  induction j generalizing v with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
    exact .inl rfl
  | succ j ih =>
    rw [run_add] at hv
    obtain ⟨w,hw,hv⟩ := (PMF.mem_support_bind_iff _ _ _).mp hv
    rw [run_one] at hv
    by_cases hit : ∃ i, P[w.pc]? = some i ∧ writeTarget w.mem i = some a
    · obtain ⟨i,fetch,eq⟩ := hit
      exact .inr (bound j le w hw i fetch a eq v hv)
    · rw [step_outside P w v a (fun _ i hi ha => hit ⟨i,hi,ha⟩) hv]
      exact ih (Nat.le_of_succ_le le) hw

theorem Regular.write_bound {t : Text} (reg : Regular t) (path : Steps W t x.mem u log.length)
    (live : x.halted = false) (here : At P x.pc (image t x.pc))
    (trace : Chunks.Follows P x log)
    (small : ∀ e ∈ log.filterMap id, transferFits (W.env (lowered t).size).width e) :
    WriteBound P x log.length (2*(W.env (lowered t).size).width+1) := by
  have cap := reg.operands path live here
  obtain ⟨z, _, _, alive, spans⟩ := path x rfl
  have law := (spans P live here _ le_rfl).run
  intro j hj v hv i fetch a hit w hw
  have on := live_prefix law (alive live) hj.le hv
  obtain ⟨op, mem, eq⟩ := confined path rfl live here hj hv
  obtain rfl := Option.some.inj (fetch.symm.trans eq)
  have ok : ordinary i = true := by
    change i ∈ image t x.pc at mem
    rw [reg.shift] at mem
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
    have h := List.all_eq_true.mp reg.plain r hr
    cases r <;> exact h
  rw [ordinary_step ok on fetch] at hw
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hw
  apply result_bits ok (cap j hj v hv on i fetch) _ hit
  intro e he
  have observe := trace j hj v hv
  rw [fetch, he] at observe
  exact small e (List.mem_filterMap.mpr ⟨_, List.getElem_mem hj, observe.symm⟩)

theorem write_bound (path : Steps W text x.mem u log.length)
    (live : x.halted = false) (here : At P x.pc (code x.pc))
    (trace : Chunks.Follows P x log) (events : log.filterMap id = schedule p d A)
    (fit : wordBound m n (Grid.entryBits A) ≤ W.width) :
    WriteBound P x log.length (2*(W.env 96).width+1) := by
  refine regular.write_bound path live here trace ?_
  rw [events]
  intro e hin
  have wide : wordBound m n (Grid.entryBits A) ≤ (W.env 96).width :=
    fit.trans (by simp [Window.env]; omega)
  have val := schedule_bound p d A e hin
  cases e <;> exact Nat.le_trans val wide

#print axioms write_bound

end CVPRelease.GridRAM
