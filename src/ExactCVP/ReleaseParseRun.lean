import ExactCVP.ReleaseParseTrace

/-!
# The charged placed execution

Use the final program cut at the return address to match the fine-grained
write trace with the charged path. A second live exit there is impossible.
Extension to the actual host preserves every intermediate law.
-/

namespace CVPRelease.Parse

open LinftySVP.Algorithm (Program State Memory Instr space WellFormed run step run_add
  run_one run_halted run_support_extend exec_space_growth instructionCost deterministicState
  peak_le_initial_plus_twice_elapsed)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open CVPBase CVPBase.Encoding
open CVPBase.IntegerStream (Slice)

variable {P Q : Program} {s t v : State} {a e F L j k N : ℕ}
  {xs tail : List Bool} {fs : List Signed}

private theorem supported_pc (law : run P j s = PMF.pure t) (live : t.halted = false)
    (early : k < j) (hv : v ∈ (run P k s).support) : v.pc < P.length := by
  by_contra! out
  obtain ⟨u, hu, rest⟩ := run_support_extend P s v early.le hv
  rw [law, PMF.mem_support_pure_iff] at hu
  subst u
  have stop : step P v = PMF.pure {v with halted := true} := by
    have none := List.getElem?_eq_none out
    cases h : v.halted with
    | false => simp only [step, FasterSVP.RAM.step, h, Bool.false_eq_true, ite_false, none]
    | true =>
      rw [LinftySVP.Algorithm.step_halted _ _ h]
      rw [← h]
  rw [show j - k = 1 + (j - k - 1) by omega, run_add, run_one, stop, PMF.pure_bind,
    run_halted _ _ _ rfl, PMF.mem_support_pure_iff] at rest
  rw [rest] at live
  contradiction

private theorem same_exit (p : Segment P s t j N) (out : P.length ≤ t.pc)
    (law : run P k s = PMF.pure v) (live : v.halted = false) (endPC : P.length ≤ v.pc) :
    j = k ∧ t = v := by
  have ht : t ∈ (run P j s).support := by rw [p.law]; simp
  have hv : v ∈ (run P k s).support := by rw [law]; simp
  have eq : j = k := by
    rcases lt_trichotomy j k with lt | eq | gt
    · exact (out.not_gt (supported_pc law live lt ht)).elim
    · exact eq
    · exact (endPC.not_gt (supported_pc p.law p.live gt hv)).elim
  rw [eq, law, PMF.mem_support_pure_iff] at ht
  exact ⟨eq, ht⟩

private theorem Segment.link (p : Segment P s t j N) (atZero : At Q 0 P) :
    Segment Q s t j N := by
  refine ⟨(Input.run_extension p.law p.live atZero le_rfl).trans p.law, p.live, ?_⟩
  intro k early v hv running i fetch a hit
  rw [Input.run_extension p.law p.live atZero early.le] at hv
  have found := atZero v.pc (supported_pc p.law p.live early hv)
  rw [Nat.zero_add, fetch] at found
  exact p.pre k early v hv running i found.symm a hit

private theorem cut_at (place : At P e (code e)) : At (P.take (e + 46)) e (code e) := by
  intro i hi
  have lt : e + i < e + 46 := Nat.add_lt_add_left (by simpa using hi) _
  rw [List.getElem?_take, ite_eq_left lt, place i hi]

private theorem take_at (P : Program) (n : ℕ) : At P 0 (P.take n) := by
  intro i hi
  rw [List.length_take] at hi
  rw [Nat.zero_add, List.getElem?_take, ite_eq_left (by omega : i < n)]

/-- A first deterministic instruction accounts for the sparse memory even
when the incoming peak counter is stale. Only a change of PC is needed to
exclude zero fuel. -/
theorem peak_after_first {i : Instr} (fetch : P[s.pc]? = some i)
    (nh : i ≠ .halt) (nr : ∀ r, i ≠ .randBit r) (live : s.halted = false)
    (law : run P j s = PMF.pure t) (pc : t.pc ≠ s.pc) :
    WellFormed t ∧ t.peak ≤ max s.peak (space s.mem) + 2 * (t.time - s.time) := by
  cases j with
  | zero =>
    have eq : t = s := (PMF.mem_support_pure_iff _ _).mp
      (show t ∈ (run P 0 s).support by rw [law]; simp)
    subst t
    omega
  | succ k =>
    let v := deterministicState s i
    have start : step P s = PMF.pure v :=
      LinftySVP.Algorithm.step_deterministic P s i live fetch nh nr
    change (step P s).bind (run P k) = _ at law
    rw [start, PMF.pure_bind] at law
    have support : t ∈ (run P k v).support := by rw [law]; simp
    have ok : WellFormed v := le_max_right _ _
    have time : v.time = s.time + instructionCost s.mem i := rfl
    have peak : v.peak = max s.peak (space (i.exec s.pc s.mem).2) := rfl
    have growth := exec_space_growth i s.mem s.pc
    have after := (FasterSVP.RAM.run_mono P k v t support).1
    have cost := peak_le_initial_plus_twice_elapsed P k v t ok support
    exact ⟨Input.run_wellFormed ok support, by omega⟩

/-- The exact rate used in the path proof. Its address parameters are
logarithmic, including the absolute PC at a nonzero placement. -/
def rate (e a L : ℕ) : ℕ :=
  32 + 16 * ((e + 46).size + (a + L).size + L)

/-- Uniform cost independent of the bit values and the rest of memory. -/
def budget (e F L : ℕ) : ℕ := (13 * L + 10) * (32 + 16 * ((e + 46).size + F.size + L))

/-- A single charged return, with the exact write set and all commit visits.
No new memory, clock or caller state is supplied at the exit. -/
structure Returned (P : Program) (s : State) (a : ℕ) (xs : List Bool)
    (fs : List Signed) (tail : List Bool) (j : ℕ) (t : State) : Prop
    extends Segment P s t j fs.length where
  pc : t.pc = s.pc + 46
  result : Result a xs fs tail t.mem
  countPoint : CountPoint P s s.pc (30 + fs.length) (3 + loopSteps fs tail) j
  calls : Calls P s s.pc a 30 3 fs j
  duration : j ≤ 13 * xs.length + 10
  time : t.time ≤ s.time + j * rate s.pc a xs.length
  well : WellFormed t
  peak : t.peak ≤ max s.peak (space s.mem) + 2 * (t.time - s.time)
  before : ∀ k < j, ∀ v ∈ (run P k s).support, v.pc < s.pc + 46

/-- The framing-indexed refinement. The weaker gap here depends only on
complete fields. The public total theorem below needs no such preview. -/
theorem framed_run (place : At P s.pc (code s.pc)) (live : s.halted = false)
    (ptr : s.mem 1 = ↑a) (len : s.mem 0 = ↑xs.length) (raw : Slice s.mem a xs)
    (gap : 30 + fs.length ≤ a) (cap : a + xs.length ≤ F) (fr : Framing xs fs tail) :
    ∃ j t, Returned P s a xs fs tail j t := by
  let Q := P.take (s.pc + 46)
  have short : At Q s.pc (code s.pc) := cut_at place
  have link : At P 0 Q := take_at _ _
  have bound : Q.length ≤ s.pc + 46 := by simp [Q]
  obtain ⟨j, t, trace, pc, point, calls⟩ := trace_run short live ptr len raw gap cap fr
  obtain ⟨m, k, steps, path, last, table, _⟩ := IntegerStream.path_run (placed short)
    ptr len raw gap fr.wire fr.ending (k := xs.length) (fun _ hf => fr.width hf)
  obtain ⟨v, law, pos, out, running, pay⟩ := Input.path_run_old (s := s) path rfl rfl live
  obtain ⟨rfl, rfl⟩ := same_exit trace (by omega) law running (by omega)
  have host := trace.link link
  have fetch : P[s.pc]? = some (.add 6 1 0) := place 0 (by rw [code_length]; decide)
  obtain ⟨well, peak⟩ := peak_after_first fetch (by simp) (by simp) live host.law (by omega)
  rw [← out] at last table
  have ext := fun {k : ℕ} (le : k ≤ j) => Input.run_extension trace.law trace.live link le
  refine ⟨j, t, host, pc, ⟨fr, last, ?_, slice_frame raw gap host.frame⟩, ?_, ?_,
    steps, pay, well, peak, ?_⟩
  · intro i
    exact table i.val _ (List.getElem?_eq_getElem i.isLt)
  · obtain ⟨u, found, data⟩ := point.reach
    have le : 3 + loopSteps fs tail ≤ j := by rw [point.duration]; omega
    exact ⟨point.duration, u, (ext le).trans found, data⟩
  · intro pre f rest eq
    obtain ⟨le, u, atStore, data⟩ := calls pre f rest eq
    exact ⟨le, u, (ext (by omega)).trans atStore, data⟩
  · intro k early u hu
    rw [ext early.le] at hu
    exact (supported_pc trace.law trace.live early hu).trans_le bound

namespace Returned

/-- The parser has an exact duration even on malformed input. -/
theorem exact_steps (h : Returned P s a xs fs tail j t) : j = ticks fs tail :=
  h.countPoint.duration

/-- An equivalent expression separating the fixed exit costs and the charge
for each unary one scanned before the truncation guard fails. -/
theorem steps_formula (h : Returned P s a xs fs tail j t) :
    j = (fs.map (fun f => 19 * f.digits.length + 26)).sum +
      (if tail = [] then 10 else 14 + 10 * (tail.length / 2)) := by
  rw [h.exact_steps]
  have round : roundSteps = fun f => 19 * f.digits.length + 26 := by
    funext f
    unfold roundSteps scanSteps
    omega
  unfold ticks loopSteps exitSteps
  rw [round]
  cases tail <;> simp <;> omega

/-- The actual final two instructions are the shared structured count block.
They finish at the original return state with its complete time and peak. -/
theorem count_visit (h : Returned P s a xs fs tail j t) (place : At P s.pc (code s.pc)) :
    ∃ u, run P (j - 2) s = PMF.pure u ∧ u.pc = s.pc + 44 ∧ u.halted = false ∧
      u.mem 7 = ↑(30 + fs.length) ∧
      Visit (window (30 + fs.length) 0) Input.countOps Input.countWrites P u t ∧
      t.mem 10 = 30 ∧ t.mem 11 = ↑fs.length := by
  obtain ⟨u, law, pc, live, out⟩ := h.countPoint.reach
  obtain ⟨v, hit⟩ := (count_block out (by omega)).visit (P := P) live
    (by rw [pc]; exact count_at place)
  have same : v = t := by
    have done : run P j s = PMF.pure v := by
      rw [h.countPoint.duration, Input.continue_run law]
      exact hit.span.run
    have hv : v ∈ (run P j s).support := by rw [done]; simp
    rwa [h.law, PMF.mem_support_pure_iff] at hv
  subst v
  refine ⟨u, by rw [h.countPoint.duration, Nat.add_sub_cancel]; exact law,
    pc, live, out, hit, ?_, h.result.count⟩
  rw [hit.mem]
  simp [Input.countOps, LinftySVP.Layered.Main.Impl.Kit.evalBlock,
    LinftySVP.Algorithm.Structured.Named.Op.lower,
    LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply]

theorem resume (h : Returned P s a xs fs tail j t) (fuel : ℕ) :
    run P (j + fuel) s = run P fuel t := Input.continue_run h.law fuel

theorem read (h : Returned P s a xs fs tail j t) :
    IntegerInput.observe t.mem = fs.map Signed.integer := by
  apply List.ext_getElem
  · simp [IntegerInput.observe, h.result.count]
  · intro i _ hi
    simp only [IntegerInput.observe, List.getElem_ofFn]
    exact RSA.RAM.Lib.Compose.wordsAt_get h.result.table i hi

theorem bounds (h : Returned P s a xs fs tail j t) (cap : a + xs.length ≤ F) :
    t.time ≤ s.time + budget s.pc F xs.length ∧
    t.peak ≤ max s.peak (space s.mem) + 2 * budget s.pc F xs.length := by
  have r : rate s.pc a xs.length ≤ 32 + 16 * ((s.pc + 46).size + F.size + xs.length) := by
    have := Nat.size_le_size cap
    unfold rate
    omega
  have clock : t.time ≤ s.time + budget s.pc F xs.length :=
    h.time.trans (Nat.add_le_add_left (Nat.mul_le_mul h.duration r) _)
  have peak := h.peak
  exact ⟨clock, by omega⟩

theorem frame (h : Returned P s a xs fs tail j t) :
    SameOutside (writes fs.length) s.mem t.mem := h.toSegment.frame

/-- At every intermediate fuel the unused output tail, the reserved gap
and every cell at or beyond the source remain unchanged. -/
theorem prefix_bounds (h : Returned P s a xs fs tail j t) (cap : a + xs.length ≤ F)
    (le : k ≤ j) (hv : v ∈ (run P k s).support) :
    v.halted = false ∧ v.time ≤ s.time + budget s.pc F xs.length ∧
    v.peak ≤ max s.peak (space s.mem) + 2 * budget s.pc F xs.length ∧
    SameOutside (writes fs.length) s.mem v.mem := by
  obtain ⟨u, hu, rest⟩ := run_support_extend P s v le hv
  rw [h.law, PMF.mem_support_pure_iff] at hu
  subst u
  obtain ⟨time, peak⟩ := FasterSVP.RAM.run_mono P _ v t rest
  obtain ⟨cost, storage⟩ := h.bounds cap
  refine ⟨?_, time.trans cost, peak.trans storage, h.pre.frame k le v hv⟩
  cases halt : v.halted with
  | false => rfl
  | true =>
    rw [run_halted _ _ _ halt, PMF.mem_support_pure_iff] at rest
    have := h.live
    rw [rest, halt] at this
    contradiction

/-- The next unwritten cell is protected even if a partial field remains. -/
theorem untouched (h : Returned P s a xs fs tail j t) (i : ℕ) (hi : 30 + fs.length ≤ i) :
    t.mem i = s.mem i := h.frame i (by rw [mem_writes]; omega)

theorem bank (h : Returned P s a xs fs tail j t) (cap : a + xs.length ≤ F)
    (gap : 30 + fs.length ≤ a) (i : ℕ) (hi : F ≤ i) : t.mem i = s.mem i :=
  h.untouched i (by omega)

end Returned
end CVPRelease.Parse

#print axioms CVPRelease.Parse.framed_run
#print axioms CVPRelease.Parse.Returned.steps_formula
#print axioms CVPRelease.Parse.Returned.count_visit
#print axioms CVPRelease.Parse.Returned.bounds
#print axioms CVPRelease.Parse.Returned.prefix_bounds
#print axioms CVPRelease.Parse.Returned.read
