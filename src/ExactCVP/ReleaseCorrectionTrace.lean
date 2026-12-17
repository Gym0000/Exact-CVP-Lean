import ExactCVP.ReleaseCorrectionCode

/-!
# The exact instruction prefix in an arbitrary host

Padding by halt is used only to construct a proof. A certified path cannot
fetch a halt. Its fetches therefore transport to any placement, and the
same path can be replayed with arbitrary clocks.
-/

namespace CVPRelease.Correction

open LinftySVP.Algorithm (Program State Memory Instr run bits deterministicState
  WellFormed space instructionCost)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open Pilot.Relay (lower lowerInstr lower_fetch lower_cost)
open CVPBase.RAM (Path permitted)

theorem code_clean (e : ℕ) : (code e).all Pilot.Relay.oldClean = true := rfl

/-- The direct operands of the whole fragment are in the low register bank. -/
def bankOK : Instr → Bool
  | .const d _ | .jmpPos d _ => decide (d < 30)
  | .load d p | .store d p => decide (d < 30 ∧ p < 30)
  | .add d a b | .sub d a b | .mul d a b | .emod d a b | .ediv d a b =>
    decide (d < 30 ∧ a < 30 ∧ b < 30)
  | _ => false

theorem code_bank (e : ℕ) : (code e).all bankOK = true := rfl

def image (e : ℕ) : Program := List.replicate e .halt ++ code e

variable {e a b k j rate limit : ℕ} {P : Program} {s z : State} {m u : Memory}

theorem image_at (e : ℕ) : At (image e) e (code e) := by
  simpa only [image, List.length_replicate, Nat.zero_add] using
    (At.self (List.replicate e (.halt : Instr) ++ code e)).right

theorem image_fetch {i : Instr} (h : (image e)[a]? = some i) (nh : i ≠ .halt) :
    e ≤ a ∧ a < e+120 ∧ bankOK i = true ∧ ∀ Q, At Q e (code e) → Q[a]? = some i := by
  have hi := (List.getElem?_eq_some_iff.mp h).choose
  simp only [image, List.length_append, List.length_replicate, code_length] at hi
  have lo : e ≤ a := by
    by_contra! lt
    rw [image, List.getElem?_append_left (by simpa using lt), List.getElem?_replicate,
      ite_eq_left lt, Option.some.injEq] at h
    exact nh h.symm
  have idx : a - e < (code e).length := by rw [code_length]; omega
  have get := image_at e _ idx
  rw [Nat.add_sub_of_le lo, h] at get
  refine ⟨lo, hi, List.all_eq_true.mp (code_bank e) i (List.mem_of_getElem? get.symm), ?_⟩
  intro Q place
  simpa only [Nat.add_sub_of_le lo, ← get] using place _ idx

/-- A path from the padded image is a path in every host at this entry. -/
theorem rehost (h : Path (lower (image e)) limit rate a m b u k)
    (place : At P e (code e)) : Path (lower P) limit rate a m b u k := by
  have fetch {pc : ℕ} {i : CVPMachine.RAM.Instr}
      (f : (lower (image e))[pc]? = some i) (ok : i ≠ .halt) : (lower P)[pc]? = some i := by
    rw [lower_fetch, Option.map_eq_some_iff] at f
    obtain ⟨op, get, rfl⟩ := f
    have valid : op ≠ .halt := by rintro rfl; exact ok rfl
    rw [lower_fetch, (image_fetch get valid).2.2.2 P place]
    rfl
  induction h with
  | one f ok eff cost => exact .one (fetch f (by rintro rfl; contradiction)) ok eff cost
  | store f ptr bound cost => exact .store (fetch f (by simp)) ptr bound cost
  | seq _ _ left right => exact left.seq right

/-- Every charged step is a real deterministic fetch. -/
def Trace (P : Program) (s : State) (k rate : ℕ) : Prop :=
  ∀ j < k, ∃ v : State, ∃ i : Instr, run P j s = PMF.pure v ∧ v.halted = false ∧
    P[v.pc]? = some i ∧ i ≠ .halt ∧ (∀ d, i ≠ .randBit d) ∧ instructionCost v.mem i ≤ rate

private theorem single {i : CVPMachine.RAM.Instr}
    (live : s.halted = false) (fetch : (lower P)[s.pc]? = some i)
    (ok : i ≠ .halt) (nr : ∀ d, i ≠ .randBit d) (cost : i.cost s.mem ≤ rate) :
    Trace P s 1 rate := by
  intro j hj
  obtain rfl := Nat.lt_one_iff.mp hj
  rw [lower_fetch, Option.map_eq_some_iff] at fetch
  obtain ⟨op, get, rfl⟩ := fetch
  rw [lower_cost] at cost
  exact ⟨s, op, rfl, live, get, by rintro rfl; exact ok rfl,
    fun d => by rintro rfl; exact nr d rfl, cost⟩

theorem path_trace (h : Path (lower P) limit rate a m b u k) (pc : s.pc = a)
    (mem : s.mem = m) (live : s.halted = false) : Trace P s k rate := by
  induction h generalizing s with
  | @one x y _ _ i fetch ok _ cost =>
    subst x y
    exact single live fetch (by rintro rfl; contradiction)
      (fun _ => by rintro rfl; contradiction) cost
  | @store x y _ _ _ fetch _ _ cost =>
    subst x y
    exact single live fetch (by simp) (by simp) cost
  | @seq _ _ _ _ _ _ p q first _ ih₁ ih₂ =>
    intro j hj
    by_cases early : j < p
    · exact ih₁ pc mem live j early
    obtain ⟨v, law, pos, data, running, _⟩ := Input.path_run_old first pc mem live
    rw [show j = p + (j-p) by omega, Input.continue_run law]
    exact ih₂ pos data running _ (by omega)

theorem pure_eq {x y : State} (h : PMF.pure x = PMF.pure y) : x = y :=
  (PMF.mem_support_pure_iff y x).mp (by rw [← h]; simp)

theorem Trace.unique {r : ℕ} {v : State} (h : Trace (image e) s k rate)
    (g : Trace (image e) s j r) (hz : run (image e) k s = PMF.pure z)
    (hv : run (image e) j s = PMF.pure v) (pz : z.pc = e+120) (pv : v.pc = e+120) :
    k = j ∧ z = v := by
  rcases lt_trichotomy k j with less | eq | more
  · obtain ⟨w, i, law, _, get, nh, _⟩ := g k less
    obtain rfl := pure_eq (law.symm.trans hz)
    have := (image_fetch get nh).2.1
    omega
  · subst j
    exact ⟨rfl, pure_eq (hz.symm.trans hv)⟩
  · obtain ⟨w, i, law, _, get, nh, _⟩ := h j more
    obtain rfl := pure_eq (law.symm.trans hv)
    have := (image_fetch get nh).2.1
    omega

theorem Trace.link (h : Trace (image e) s k rate) (place : At P e (code e)) (le : j ≤ k) :
    run P j s = run (image e) j s := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨v, i, law, live, get, nh, nr, _⟩ := h j le
    rw [Input.continue_run ((ih (by omega)).trans law), Input.continue_run law,
      LinftySVP.Algorithm.run_one, LinftySVP.Algorithm.run_one,
      LinftySVP.Algorithm.step_deterministic P v i live
        ((image_fetch get nh).2.2.2 P place) nh nr,
      LinftySVP.Algorithm.step_deterministic _ v i live get nh nr]

/-- Even an incoming peak below the live storage is allowed. The first
actual step records its new memory and pays for any growth. -/
theorem peak_of_first {i : Instr} (law : run P k s = PMF.pure z)
    (pos : 0 < k) (live : s.halted = false) (get : P[s.pc]? = some i)
    (nh : i ≠ .halt) (nr : ∀ d, i ≠ .randBit d) :
    WellFormed z ∧ z.peak ≤ max s.peak (space s.mem) + 2 * (z.time - s.time) := by
  cases k with
  | zero => omega
  | succ k =>
    let v := deterministicState s i
    change (LinftySVP.Algorithm.step P s).bind (run P k) = _ at law
    rw [LinftySVP.Algorithm.step_deterministic P s i live get nh nr, PMF.pure_bind] at law
    have supp : z ∈ (run P k v).support := by rw [law]; simp
    have well : WellFormed v := le_max_right ..
    have head : v.peak + 2*s.time ≤ max s.peak (space s.mem) + 2*v.time := by
      have := LinftySVP.Algorithm.exec_space_growth i s.mem s.pc
      change max s.peak (space (i.exec s.pc s.mem).2) + 2*s.time ≤
        max s.peak (space s.mem) + 2*(s.time + instructionCost s.mem i)
      omega
    have := LinftySVP.Algorithm.run_peak_time_invariant P k v z _ _ well head supp
    exact ⟨Input.run_wellFormed well supp, by omega⟩

end CVPRelease.Correction

#print axioms CVPRelease.Correction.rehost
#print axioms CVPRelease.Correction.path_trace
#print axioms CVPRelease.Correction.peak_of_first
