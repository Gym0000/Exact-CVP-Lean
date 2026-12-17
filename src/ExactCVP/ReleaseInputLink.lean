import ExactCVP.ReleaseInputRun

/-!
# Linking at a live return

Any program extension at the end of a live run preserves the entire prefix,
including its clock and all intermediate probability laws. Thus we may choose
the loader's duration and exact return state before seeing the continuation.
-/

namespace CVPRelease.Input

open CVPBase.Encoding

variable {P Q : LinftySVP.Algorithm.Program} {s z : LinftySVP.Algorithm.State}
  {j k : ℕ} {xs tail : List Bool} {zs : List ℤ}

private theorem before_end (law : LinftySVP.Algorithm.run P j s = PMF.pure z)
    (live : z.halted = false) (early : k < j) {v : LinftySVP.Algorithm.State}
    (hv : v ∈ (LinftySVP.Algorithm.run P k s).support) : v.pc < P.length := by
  by_contra! out
  have fetch := List.getElem?_eq_none out
  have stop : LinftySVP.Algorithm.step P v = PMF.pure {v with halted := true} := by
    rcases v with ⟨pc, mem, _ | _, time, peak⟩
    · simp only [LinftySVP.Algorithm.step, FasterSVP.RAM.step, Bool.false_eq_true, ite_false,
        fetch]
    · rfl
  obtain ⟨t, ht, rest⟩ := LinftySVP.Algorithm.run_support_extend P s v early.le hv
  rw [law, PMF.mem_support_pure_iff] at ht
  subst t
  rw [show j - k = 1 + (j - k - 1) by omega, LinftySVP.Algorithm.run_add,
    LinftySVP.Algorithm.run_one, stop, PMF.pure_bind, LinftySVP.Algorithm.run_halted _ _ _ rfl,
    PMF.mem_support_pure_iff] at rest
  rw [rest] at live
  contradiction

/-- A live endpoint rules out all earlier off-image fetches, including on
paths of a randomized prefix. The caller can append any instructions. -/
theorem run_extension (law : LinftySVP.Algorithm.run P j s = PMF.pure z)
    (live : z.halted = false) (place : LinftySVP.Algorithm.Structured.At Q 0 P)
    (le : k ≤ j) : LinftySVP.Algorithm.run Q k s = LinftySVP.Algorithm.run P k s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [LinftySVP.Algorithm.run_add, LinftySVP.Algorithm.run_add, ih (by omega)]
    apply PMF.ext
    intro t
    rw [PMF.bind_apply, PMF.bind_apply]
    apply tsum_congr
    intro v
    by_cases hv : v ∈ (LinftySVP.Algorithm.run P k s).support
    · have fetch := place v.pc (before_end law live le hv)
      rw [Nat.zero_add] at fetch
      simp only [LinftySVP.Algorithm.run_one, LinftySVP.Algorithm.step, FasterSVP.RAM.step, fetch]
    · have zero : LinftySVP.Algorithm.run P k s v = 0 := by
        simpa only [PMF.mem_support_iff, not_not] using hv
      rw [zero, zero_mul, zero_mul]

/-- The original write restriction remains valid in the linked executable. -/
theorem Returned.link (h : Returned P s xs tail zs j z)
    (place : LinftySVP.Algorithm.Structured.At Q 0 P) : Returned Q s xs tail zs j z := by
  refine ⟨(run_extension h.law h.live place le_rfl).trans h.law, h.pc, h.live, h.result,
    ?_, h.duration, h.time, h.well, h.peak⟩
  intro k early v hv running i found a hit
  rw [run_extension h.law h.live place early.le] at hv
  have fetch := place v.pc (before_end h.law h.live early hv)
  rw [Nat.zero_add, found] at fetch
  exact h.writes k early v hv running i fetch.symm a hit

/-- The program, its suffix, and the observation fuel may all be chosen
after the common duration and the complete deterministic return state. -/
theorem uniform_encode (zs : List ℤ) :
    ∃ j z, ∀ P : LinftySVP.Algorithm.Program, LinftySVP.Algorithm.Structured.At P 0 loader →
      Loaded P (encode zs) [] zs j z := by
  obtain ⟨j, z, h⟩ := encode_run (LinftySVP.Algorithm.Structured.At.self loader) zs
  exact ⟨j, z, fun _ place => h.link place⟩

theorem Loaded.execute_add (h : Loaded P xs tail zs j z) (fuel : ℕ) :
    LinftySVP.Algorithm.execute P xs (j + fuel) = LinftySVP.Algorithm.run P fuel z :=
  h.resume fuel

/-- No instruction of the suffix is even fetched before the stated duration. -/
theorem Loaded.before (h : Loaded loader xs tail zs j z)
    (place : LinftySVP.Algorithm.Structured.At P 0 loader)
    (early : k < j) {v : LinftySVP.Algorithm.State}
    (hv : v ∈ (LinftySVP.Algorithm.execute P xs k).support) : v.pc < 88 := by
  change v ∈ (LinftySVP.Algorithm.run P k
    (LinftySVP.Algorithm.init (LinftySVP.Algorithm.loadBits xs))).support at hv
  rw [run_extension h.law h.live place early.le] at hv
  exact before_end h.law h.live early hv

/-- On the standalone returning image there is only one live exit time and
state, regardless of how the framing proof was obtained. -/
theorem Loaded.unique {ys : List Bool} {ws : List ℤ} {v : LinftySVP.Algorithm.State}
    (h : Loaded loader xs tail zs j z) (g : Loaded loader xs ys ws k v) :
    j = k ∧ z = v := by
  have here : LinftySVP.Algorithm.Structured.At loader 0 loader :=
    LinftySVP.Algorithm.Structured.At.self _
  have hz : z ∈ (LinftySVP.Algorithm.execute loader xs j).support := by
    have law : LinftySVP.Algorithm.execute loader xs j = PMF.pure z := h.law
    rw [law]; simp
  have hv : v ∈ (LinftySVP.Algorithm.execute loader xs k).support := by
    have law : LinftySVP.Algorithm.execute loader xs k = PMF.pure v := g.law
    rw [law]; simp
  have eq : j = k := by
    rcases lt_trichotomy j k with early | equal | late
    · exact ((Loaded.before g here early hz).ne h.pc).elim
    · exact equal
    · exact ((Loaded.before h here late hv).ne g.pc).elim
  subst k
  have law : LinftySVP.Algorithm.execute loader xs j = PMF.pure v := g.law
  rw [law, PMF.mem_support_pure_iff] at hz
  exact ⟨rfl, hz⟩

end CVPRelease.Input

#print axioms CVPRelease.Input.run_extension
#print axioms CVPRelease.Input.uniform_encode
#print axioms CVPRelease.Input.Loaded.execute_add
#print axioms CVPRelease.Input.Loaded.unique
