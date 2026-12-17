import ExactCVP.ReleaseBranch
import ExactCVP.ReleaseInput
import ExactCVP.ReleaseRegime
import ExactCVP.ReleasePublicCopy
import ExactCVP.ReleaseSafeStartParser

/-!
# Recover the parser's end cursor on the public machine

The public loader theorem hides registers 6 and 8. We recover them by following
the two original paths in the host cut at the return PC. Two live exits at the
end of that image must coincide, even in their accumulated clocks. Linking the
suffix back then gives the original input certificate with both extra words.
-/

namespace CVPRelease.SafeStart

open LinftySVP.Algorithm (Program Memory State loadBits run step run_add run_one run_halted)
open LinftySVP.Algorithm.Structured (At)
open CVPBase.Encoding (Signed pack)
open Spec (Basis cvpBits)

variable {m n : ℕ} {P : Program} {s z : State} {B : Basis m n} {t : Fin m → ℚ}

theorem length_pos (B : Basis m n) (t : Fin m → ℚ) : 4 ≤ (cvpBits B t).length := by
  have := Input.fields_count_le B t
  unfold Input.fieldCount at this
  omega

/-- Extra counter values at the live return from the 88 instructions. -/
structure Counters (L : ℕ) (u : Memory) : Prop where
  stop : u 6 = ↑(33 * L)
  one : u 8 = 1

private theorem cursor_path (B : Basis m n) (t : Fin m → ℚ)
    (place : At P s.pc (Input.code s.pc)) (mem : s.mem = loadBits (cvpBits B t))
    (live : s.halted = false) :
    ∃ j v, run P j s = PMF.pure v ∧ v.pc = s.pc + 88 ∧ v.halted = false ∧
      Counters (cvpBits B t).length v.mem ∧ j = loaderTicks (cvpBits B t).length (Input.fields B t).length := by
  let xs := cvpBits B t
  let fs := (Input.fields B t).map Signed.ofInt
  have wire : xs = pack fs ++ [] := by rw [List.append_nil]; rfl
  have here := Input.placed place
  unfold CVPBase.IntegerInput.code at here
  obtain ⟨u, move, ptr, saved⟩ := CVPBase.RAM.Relocate.path_run here.left xs
  have raw : CVPBase.IntegerStream.Slice u (CVPBase.RAM.Relocate.base xs.length) xs :=
    fun i hi => saved.tag ⟨i, hi⟩
  have gap : 30 + fs.length ≤ CVPBase.RAM.Relocate.base xs.length := by
    have h := CVPBase.IntegerInput.fit fs []
    rw [← wire] at h
    omega
  obtain ⟨r, parse, done⟩ := parse_exact fs (e := s.pc+42) here.right ptr.ptr ptr.len raw gap
  obtain ⟨v, law, pc, data, running, _⟩ := Input.path_run_old move rfl mem live
  obtain ⟨w, more, out, endMem, active, _⟩ := Input.path_run_old parse pc data running
  refine ⟨_, w, (Input.continue_run law _).trans more, out, active, ?_, ?_⟩
  case refine_2 =>
    change CVPBase.RAM.Relocate.steps xs.length + parseTicks xs.length fs.length = _
    rw [show fs.length = (Input.fields B t).length from List.length_map _]
    rfl
  rw [endMem]
  refine ⟨done.last.trans ?_, done.one⟩
  have h : 4 ≤ xs.length := length_pos B t
  change ((CVPBase.RAM.Relocate.base xs.length + xs.length : ℕ) : ℤ) = ↑(33 * xs.length)
  unfold CVPBase.RAM.Relocate.base
  omega

private theorem exit_le {a b : ℕ} {v : State} (h : run P a s = PMF.pure z)
    (out : P.length ≤ z.pc) (g : run P b s = PMF.pure v) (live : v.halted = false) :
    b ≤ a := by
  by_contra! lt
  have fetch := List.getElem?_eq_none out
  have stop : ∃ w, step P z = PMF.pure w ∧ w.halted = true := by
    unfold step FasterSVP.RAM.step
    split
    · exact ⟨z, rfl, by assumption⟩
    · rw [fetch]
      exact ⟨_, rfl, rfl⟩
  obtain ⟨w, first, endRun⟩ := stop
  have hv : v ∈ (run P b s).support := by rw [g]; simp
  rw [show b = a + (1 + (b-a-1)) by omega, Input.continue_run h, run_add, run_one,
    first, PMF.pure_bind, run_halted _ _ _ endRun, PMF.mem_support_pure_iff] at hv
  exact Bool.false_ne_true (live.symm.trans (hv ▸ endRun))

/-- A strengthened loader return at any placement. There are no assumptions
on registers beyond the tagged public input or on the incoming clocks. -/
theorem loader_placed (B : Basis m n) (t : Fin m → ℚ)
    (place : At P s.pc (Input.code s.pc)) (mem : s.mem = loadBits (cvpBits B t))
    (live : s.halted = false) :
    ∃ j v, Input.Returned P s (cvpBits B t) [] (Input.fields B t) j v ∧
      Input.Resident B t v.mem ∧ Counters (cvpBits B t).length v.mem ∧
      Input.Returned (P.take (s.pc+88)) s (cvpBits B t) [] (Input.fields B t) j v ∧
      j = loaderTicks (cvpBits B t).length (Input.fields B t).length := by
  let Q := P.take (s.pc+88)
  have short : Q.length ≤ s.pc+88 := by simp [Q]
  have here : At Q s.pc (Input.code s.pc) := by
    intro i hi
    rw [Input.code_length] at hi
    exact (List.getElem?_take_of_lt (by omega : s.pc+i < s.pc+88)).trans (place i hi)
  have link : At P 0 Q := by
    intro i hi
    rw [Nat.zero_add]
    exact (List.getElem?_take_of_lt (hi.trans_le short)).symm
  obtain ⟨j, v, h, resident⟩ := Input.cvp_placed B t here mem live
  obtain ⟨k, w, law, pc, active, words, clock⟩ := cursor_path B t here mem live
  have eq := Nat.le_antisymm (exit_le law (pc ▸ short) h.law h.live)
    (exit_le h.law (h.pc ▸ short) law active)
  rw [← eq] at law clock
  have same : w ∈ (run Q j s).support := by rw [law]; simp
  rw [h.law, PMF.mem_support_pure_iff] at same
  exact ⟨j, v, h.link link, resident, same ▸ words, h, clock⟩

end CVPRelease.SafeStart

#print axioms CVPRelease.SafeStart.loader_placed
