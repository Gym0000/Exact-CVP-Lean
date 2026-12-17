import ExactCVP.ReleaseInput
import ExactCVP.ReleaseWire
import ExactCVP.ReleaseParseAnswer
import ExactCVP.ReleaseParseBoundary

/-!
# Live parsing of external signed-field streams

* Place `code e` at e for the 46-instruction version. Register 1 points to
  the first payload tag, register 0 is the number of tags. Give it cells
  0 through 11 and space for L words at 30. The actual footprint is smaller
  when fewer fields are committed. `all_inputs` accepts a `Source` with
  arbitrary 1/2 tags. `uniform` chooses the complete return state before
  seeing the host. `Returned.resume` keeps the clock and the sparse memory.
* Register 9 reports framing, register 11 counts complete fields, and
  register 7 points just beyond the table. `Returned.steps_formula` includes
  the last failed guard. `Returned.entry`, `Returned.commit` and
  `Returned.count_visit` identify the corresponding structured blocks in
  the actual run. `answer_placed` handles the payload of a public success.
* The optional `checkedCode e` reads rank from 12 and returns a combined
  acceptance bit in 2. See `checked_run` and `checked_answer_placed`.
* For a single structured text with a caller-selected high destination in
  register 7, use `Dynamic.text`, `Dynamic.runs` and `Dynamic.placed_run`.
  This convention explicitly owns the compiler control cell 256.
  `results_agree` compares both parsers, including on truncated data.

The marker decision precedes these calls. None of the parsers demands a
fresh allocation, a packed representation of memory, or canonical fields.
-/

namespace CVPRelease.Parse

open LinftySVP.Algorithm (Program State run run_add run_one step step_halt run_halted
  run_support_extend)
open LinftySVP.Algorithm.Structured (At bind_congr_support)
open CVPBase.Encoding

variable {P : Program} {s t v : State} {a L F j k : ℕ} {xs tail : List Bool}
  {fs : List Signed}

/-- Literal linking with an arbitrary prefix and suffix. -/
theorem code_at (front rest : Program) :
    At (front ++ (code front.length ++ rest)) front.length (code front.length) := by
  simpa only [Nat.zero_add] using (At.self (front ++ (code front.length ++ rest))).right.left

/-- A comparison host. Each address below the entry would halt immediately.
It is used only to prove that those addresses are never visited. -/
private def reference (e : ℕ) : Program :=
  List.replicate e .halt ++ code e

private theorem reference_at (e : ℕ) : At (reference e) e (code e) := by
  unfold reference
  simpa only [Nat.zero_add, List.length_replicate] using
    (At.self ((List.replicate e .halt : Program) ++ code e)).right

private theorem before_entry (h : Returned (reference s.pc) s a xs fs tail j t)
    (early : k < j) (hv : v ∈ (run (reference s.pc) k s).support) :
    s.pc ≤ v.pc := by
  by_contra! low
  have live := (h.prefix_bounds (F := a + xs.length) le_rfl early.le hv).1
  have fetch : (reference s.pc)[v.pc]? = some .halt := by
    rw [reference, List.getElem?_append_left (by simpa using low)]
    simp [low]
  obtain ⟨u, hu, rest⟩ := run_support_extend (reference s.pc) s v early.le hv
  rw [h.law, PMF.mem_support_pure_iff] at hu
  subst u
  rw [show j - k = 1 + (j - k - 1) by omega, run_add, run_one, step_halt _ _ live fetch,
    PMF.pure_bind, run_halted _ _ _ rfl, PMF.mem_support_pure_iff] at rest
  have := h.live
  rw [rest] at this
  contradiction

/-- Replacing both caller regions leaves every prefix law unchanged. -/
private theorem replay (h : Returned (reference s.pc) s a xs fs tail j t)
    (place : At P s.pc (code s.pc)) (le : k ≤ j) :
    run P k s = run (reference s.pc) k s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run_add, run_add, ih (by omega)]
    apply bind_congr_support
    intro v hv
    have low := before_entry h le hv
    have high := h.before k le v hv
    obtain ⟨i, eq⟩ := Nat.exists_eq_add_of_le low
    have fit : i < (code s.pc).length := by rw [code_length]; omega
    have fetch : P[v.pc]? = (reference s.pc)[v.pc]? := by
      rw [eq, place i fit, reference_at s.pc i fit]
    simp only [run_one, step, FasterSVP.RAM.step, fetch]

/-- For an arbitrary tagged source there is one framing, one exact duration
and one full exit state across all hosts at this base PC. Before that time,
no supported state fetches a caller instruction on either side. -/
theorem uniform (live : s.halted = false) (src : Source s.mem a L F) :
    let xs := read s.mem a L
    ∃ fs tail t, Framing xs fs tail ∧
      ∀ P, At P s.pc (code s.pc) →
        Returned P s a xs fs tail (ticks fs tail) t ∧
        ∀ k < ticks fs tail, ∀ v ∈ (run P k s).support,
          s.pc ≤ v.pc ∧ v.pc < s.pc + 46 := by
  intro xs
  obtain ⟨fs, tail, j, t, h, _⟩ := all_inputs (reference_at s.pc) live src
  have fuel := h.exact_steps
  subst j
  refine ⟨fs, tail, t, h.result.split, ?_⟩
  intro P place
  have len : xs.length = L := read_length ..
  have gap : 30 + fs.length ≤ a := by
    have count := h.result.split.count
    have := src.gap
    rw [read_length] at count
    omega
  have cap : a + xs.length ≤ F := by rw [len]; exact src.cap
  obtain ⟨j, u, g⟩ := framed_run (xs := xs) place live src.ptr
    (by rw [len]; exact src.len) src.tags.slice gap cap h.result.split
  have fuel := g.exact_steps
  subst j
  have same : u = t := by
    have hv : u ∈ (run P (ticks fs tail) s).support := by rw [g.law]; simp
    rwa [replay h place le_rfl, h.law, PMF.mem_support_pure_iff] at hv
  subst u
  refine ⟨g, ?_⟩
  intro k early v hv
  rw [replay h place early.le] at hv
  exact ⟨before_entry h early hv, h.before k early v hv⟩

end CVPRelease.Parse

#print axioms CVPRelease.Parse.initOps
#print axioms CVPRelease.Parse.commitOps
#print axioms CVPRelease.Input.countText
#print axioms CVPRelease.Parse.rankOps
#print axioms CVPRelease.Parse.Dynamic.seedOps
#print axioms CVPRelease.Parse.Dynamic.getOps
#print axioms CVPRelease.Parse.Dynamic.unaryOps
#print axioms CVPRelease.Parse.Dynamic.digitOps
#print axioms CVPRelease.Parse.Dynamic.signOps
#print axioms CVPRelease.Parse.Dynamic.body
#print axioms CVPRelease.Parse.code
#print axioms CVPRelease.Parse.checkedCode
#print axioms CVPRelease.Parse.Dynamic.text
#print axioms CVPRelease.Parse.Dynamic.image
#print axioms CVPRelease.Parse.code_clean
#print axioms CVPRelease.Parse.checked_clean
#print axioms CVPRelease.Parse.Dynamic.clean
#print axioms CVPRelease.Parse.framed_run
#print axioms CVPRelease.Parse.placed_run
#print axioms CVPRelease.Parse.Returned.resume
#print axioms CVPRelease.Parse.Returned.exact_steps
#print axioms CVPRelease.Parse.Returned.coefficients
#print axioms CVPRelease.Parse.Dynamic.Returned.runs
#print axioms CVPRelease.Parse.Dynamic.Returned.resume
#print axioms CVPRelease.Parse.uniform
#print axioms CVPRelease.Parse.all_inputs
#print axioms CVPRelease.Parse.truncated_run
#print axioms CVPRelease.Parse.answer_placed
#print axioms CVPRelease.Parse.checked_run
#print axioms CVPRelease.Parse.checked_answer_placed
#print axioms CVPRelease.Parse.Dynamic.runs
#print axioms CVPRelease.Parse.Dynamic.placed_run
#print axioms CVPRelease.Parse.Dynamic.answer_placed
