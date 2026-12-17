import ExactCVP.ReleaseCorrPassInside

/-! # Changing an unwritten cell to a word wider than any actual operand -/

namespace CVPRelease.CorrPass

open LinftySVP.Algorithm (Program Memory State Instr run bits deterministicState)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)
open LinftySVP.Layered (memoryAddresses operands AtSteps)
open Spec (Basis Coeff)

variable {m n a q i j k f W : ℕ} {P : Program} {s y v z : State}
  {p : CorrInit.Config} {B : Basis m n} {t : Fin m → ℚ} {us R : List (Coeff n)}

/-- A real write, including a store of the value that was there already. -/
def Written (P : Program) (s : State) (k i : ℕ) : Prop :=
  ∃ j < k, ∃ w ∈ (run P j s).support, w.halted = false ∧
    ∃ op, P[w.pc]? = some op ∧ writeTarget w.mem op = some i

private theorem wide_step {u w : Memory} {op : Instr} (pc : ℕ)
    (agree : ∀ l, l ≠ i → w l = u l) (big : W < bits (w i))
    (paid : ∀ x ∈ operands w op, bits x ≤ W) (away : writeTarget u op ≠ some i) :
    i ∉ memoryAddresses u op ∧ (op.exec pc w).1 = (op.exec pc u).1 ∧
    (op.exec pc w).2 i = w i ∧ ∀ l, l ≠ i → (op.exec pc w).2 l = (op.exec pc u).2 l := by
  have miss (l : ℕ) (read : w l ∈ operands w op) : i ≠ l := by
    rintro rfl
    exact big.not_ge (paid _ read)
  cases op with
  | load d a =>
    have ptr := miss a (by simp [operands])
    have src := miss (w a).toNat (by simp [operands])
    have addr := agree a ptr.symm
    rw [addr] at src
    simp only [writeTarget, ne_eq, Option.some.injEq] at away
    simp [memoryAddresses, FasterSVP.RAM.Instr.exec, addr, agree _ src.symm, ptr, src,
      Ne.symm away, Finsupp.update_apply]
    intro l hl
    simp only [agree l hl]
  | store a b =>
    have ptr := miss a (by simp [operands])
    have val := miss b (by simp [operands])
    simp only [writeTarget, ne_eq, Option.some.injEq] at away
    simp [memoryAddresses, FasterSVP.RAM.Instr.exec, agree _ ptr.symm, agree _ val.symm,
      ptr, val, Ne.symm away, Finsupp.update_apply]
    intro l hl
    simp only [agree l hl]
  | jmpPos a target =>
    have ptr := miss a (by simp [operands])
    simp [memoryAddresses, FasterSVP.RAM.Instr.exec, agree _ ptr.symm, ptr]
    exact agree
  | halt => exact ⟨by simp [memoryAddresses], rfl, rfl, agree⟩
  | const d _ | randBit d =>
    simp only [writeTarget, ne_eq, Option.some.injEq] at away
    simp [memoryAddresses, FasterSVP.RAM.Instr.exec, Ne.symm away, Finsupp.update_apply]
    intro l hl; simp only [agree l hl]
  | add d a b | sub d a b | mul d a b | ediv d a b | emod d a b =>
    have lhs := miss a (by simp [operands])
    have rhs := miss b (by simp [operands])
    simp only [writeTarget, ne_eq, Option.some.injEq] at away
    simp [memoryAddresses, FasterSVP.RAM.Instr.exec, agree _ lhs.symm, agree _ rhs.symm,
      lhs, rhs, Ne.symm away, Finsupp.update_apply]
    intro l hl
    simp only [agree l hl]

private theorem advance {op : Instr} (law : run P j s = PMF.pure v) (live : v.halted = false)
    (get : P[v.pc]? = some op) (nh : op ≠ .halt) (nr : ∀ l, op ≠ .randBit l) :
    run P (j+1) s = PMF.pure (deterministicState v op) := by
  rw [Input.continue_run law, LinftySVP.Algorithm.run_one,
    LinftySVP.Algorithm.step_deterministic P v op live get nh nr]

namespace Execution

variable (r : Execution p B t us R a q P s y v z k)
include r

theorem fetch (lt : j < prepTicks n+k) {w : State} (hw : w ∈ (run P j s).support) :
    ∃ op : Instr, P[w.pc]? = some op ∧ op ≠ .halt ∧ ∀ b, op ≠ .randBit b := by
  obtain ⟨op, get, nh⟩ := fetch_live r.law r.live lt hw
  obtain ⟨lo, hi, _⟩ := r.inside j lt w hw
  obtain ⟨l, pc⟩ := Nat.exists_eq_add_of_le lo
  have len : l < (program s.pc).length := by rw [program_length]; omega
  rw [pc, r.code l len] at get
  have clean := List.all_eq_true.mp (program_clean _) op (List.mem_of_getElem? get)
  exact ⟨op, (by rw [pc, r.code l len, get]), nh, fun b eq => by subst op; contradiction⟩

/-- The other path cannot finish early, because the original PC is still
inside the image. A first read before either path writes i would have to
pay for the very wide value in the comparison run. -/
theorem compare {s' y' v' z' : State} (alt : Execution p B t us R a q P s' y' v' z' f)
    (start : s'.pc = s.pc) (edit : ∀ l, l ≠ i → s'.mem l = s.mem l)
    (big : W < bits (s'.mem i))
    (paid : AtSteps P (prepTicks n+f) s' (fun u op => ∀ x ∈ operands u op, bits x ≤ W))
    (miss : ¬ Written P s (prepTicks n+k) i) :
    AtSteps P (prepTicks n+k) s (fun u op => i ∉ memoryAddresses u op) ∧
      z'.mem i = s'.mem i := by
  have pair (j : ℕ) (le : j ≤ prepTicks n+k) :
      j ≤ prepTicks n+f ∧ ∃ u w : State, run P j s = PMF.pure u ∧ run P j s' = PMF.pure w ∧
        w.pc = u.pc ∧ w.mem i = s'.mem i ∧ (∀ l, l ≠ i → w.mem l = u.mem l) ∧
        ∀ b, b+1 = j → ∀ x ∈ (run P b s).support, ∀ op, P[x.pc]? = some op →
          i ∉ memoryAddresses x.mem op := by
    induction j with
    | zero => exact ⟨Nat.zero_le _, s, s', rfl, rfl, start, rfl, edit, fun _ bad => by omega⟩
    | succ j ih =>
      obtain ⟨bound, u, w, left, right, pc, same, agree, _⟩ := ih (by omega)
      have usupp : u ∈ (run P j s).support := by rw [left]; simp
      have wsupp : w ∈ (run P j s').support := by rw [right]; simp
      obtain ⟨_, hi, live⟩ := r.inside j le u usupp
      have lt : j < prepTicks n+f := by
        apply lt_of_le_of_ne bound
        intro endAt
        rw [endAt, alt.law, PMF.mem_support_pure_iff] at wsupp
        rw [wsupp, alt.pc, start] at pc
        omega
      have on := (alt.inside j lt w wsupp).2.2
      obtain ⟨op, get, nh, nr⟩ := r.fetch le usupp
      have get' : P[w.pc]? = some op := by rw [pc, get]
      have away : writeTarget u.mem op ≠ some i :=
        fun hit => miss ⟨j, le, u, usupp, live, op, get, hit⟩
      obtain ⟨free, next, keep, eq⟩ := wide_step u.pc agree (same.symm ▸ big : W < bits (w.mem i))
        (paid j lt w wsupp on op get') away
      refine ⟨lt, _, _, advance left live get nh nr, advance right on get' nh nr, ?_, ?_, ?_, ?_⟩
      · change (op.exec w.pc w.mem).1 = _
        rw [pc]; exact next
      · change (op.exec w.pc w.mem).2 i = _
        rw [pc, keep, same]
      · change ∀ l, l ≠ i → (op.exec w.pc w.mem).2 l = _
        rw [pc]; exact eq
      · rintro b e x hx op' getx
        obtain rfl := Nat.succ.inj e
        rw [left, PMF.mem_support_pure_iff] at hx
        subst x
        rw [get, Option.some.injEq] at getx
        exact getx ▸ free
  constructor
  · intro l lt x hx _ op get
    obtain ⟨_, _, _, _, _, _, _, _, free⟩ := pair (l+1) lt
    exact free l rfl x hx op get
  · obtain ⟨le, u, w, left, right, pc, same, _⟩ := pair _ le_rfl
    have eq := Correction.pure_eq (left.symm.trans r.law)
    subst u
    rcases le.eq_or_lt with eq | lt
    · rw [eq, alt.law] at right
      exact Correction.pure_eq right ▸ same
    · have hi := (alt.inside _ lt w (by rw [right]; simp)).2.1
      rw [pc, r.pc, start] at hi
      omega

end Execution

#print axioms Execution.compare

end CVPRelease.CorrPass
