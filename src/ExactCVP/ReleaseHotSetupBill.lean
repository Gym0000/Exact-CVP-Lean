import ExactCVP.ReleaseHotSetupPrefix

/-!
# A sample's itemized clock, including the random instructions

A supported path stops at the realized return of its own tape. All the
instruction prices below use the physical pre-instruction memory. The
write claim includes stores of zero and stores of the value already there.
-/
namespace CVPRelease.HotSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open ActualTags (queries bitLift)
open TapeRAM (Tape image)
open Edge (ExactRun)

open LinftySVP.Algorithm (Instr step run_add run_one instructionCost WellFormed advance_wellFormed)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)
open TapeRAM (tapeOut)

variable {P : Program} {x a z : State} {p F m n b k l : ℕ} {B : Basis m n} {t : Fin m → ℚ}
    {c : Bool} {y : Tape n → State} {j : Tape n → ℕ}

def Walk (P : Program) (k : ℕ) (v : ℕ → State) :=
  ∀ i < k, v (i+1) ∈ (step P (v i)).support

theorem walk (hz : z ∈ (run P k x).support) :
    ∃ v, Walk P k v ∧ v 0 = x ∧ v k = z := by
  induction k generalizing z with
  | zero =>
    exact ⟨fun _ => x, fun i h => (Nat.not_lt_zero i h).elim, rfl,
      ((PMF.mem_support_pure_iff ..).mp hz).symm⟩
  | succ k ih =>
    rw [run_add, PMF.mem_support_bind_iff] at hz
    obtain ⟨u, hu, last⟩ := hz
    rw [run_one] at last
    obtain ⟨v, path, start, done⟩ := ih hu
    refine ⟨fun i => if i ≤ k then v i else z, ?_, by simpa using start, by simp⟩
    intro i hi
    dsimp only
    rw [ite_eq_left (by omega : i ≤ k)]
    by_cases lt : i < k
    · rw [ite_eq_left (show i+1 ≤ k from lt)]; exact path i lt
    · obtain rfl : i = k := by omega
      simpa only [ite_eq_right (by omega : ¬ i+1 ≤ i), done] using last

theorem walk_via (ha : a ∈ (run P k x).support) (hz : z ∈ (run P l a).support) :
    ∃ v, Walk P (k+l) v ∧ v 0 = x ∧ v k = a ∧ v (k+l) = z := by
  obtain ⟨u, left, first, mid⟩ := walk ha
  obtain ⟨v, right, mid', last⟩ := walk hz
  let f := fun i => if i < k then u i else v (i-k)
  have before (i : ℕ) (hi : i ≤ k) : f i = u i := by
    rcases hi.eq_or_lt with rfl | lt
    · simp [f, mid, mid']
    · simp [f, lt]
  have after (i : ℕ) : f (k+i) = v i := by simp [f]
  refine ⟨f, ?_, (before _ (Nat.zero_le _)).trans first, (before _ le_rfl).trans mid,
    (after l).trans last⟩
  intro i hi
  by_cases lt : i < k
  · rw [before _ lt, before _ lt.le]
    exact left i lt
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt lt)
    rw [Nat.add_assoc, after, after]
    exact right r (by omega)

theorem Walk.reach {v : ℕ → State} (h : Walk P k v) (i l : ℕ) (hi : i+l ≤ k) :
    v (i+l) ∈ (run P l (v i)).support := by
  induction l with
  | zero => exact (PMF.mem_support_pure_iff ..).mpr rfl
  | succ l ih =>
    rw [run_add, PMF.mem_support_bind_iff, ← Nat.add_assoc]
    exact ⟨v (i+l), ih (by omega), by rw [run_one]; exact h (i+l) (by omega)⟩

theorem charge (hz : z ∈ (step P x).support) (live : z.halted = false) :
    WellFormed z ∧ ∃ op, P[x.pc]? = some op ∧ z.time = x.time + instructionCost x.mem op := by
  have on := (PublicCopy.step_paid hz live).1
  cases inst : P[x.pc]? with
  | none =>
    simp only [step, FasterSVP.RAM.step, on, Bool.false_eq_true, ite_false, inst,
      PMF.mem_support_pure_iff] at hz
    subst z
    cases live
  | some op =>
    cases op <;>
      simp only [step, FasterSVP.RAM.step, on, Bool.false_eq_true, ite_false, inst] at hz
    all_goals
      first
      | obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
        exact ⟨advance_wellFormed .., _, rfl, rfl⟩
      | obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
        exact ⟨advance_wellFormed .., _, rfl, rfl⟩

structure Receipt (c : Bool) (P : Program) (x a : State) (p F b : ℕ)
    (B : Basis m n) (t : Fin m → ℚ) (w : Tape n) (z : State) (k : ℕ)
    (v : ℕ → State) (op : ℕ → Instr) : Prop where
  path : Walk P k v
  first : v 0 = x
  draw : v (cut n) = tapeOut a w
  last : v k = z
  safe : ∀ i ≤ k, Safe c p F b B t x (v i)
  well : ∀ i ≤ k, 0 < i → WellFormed (v i)
  fetch : ∀ i < k, P[(v i).pc]? = some (op i)
  targets : ∀ i < k, ∀ d, writeTarget (v i).mem (op i) = some d →
    d ∈ writes c F m n ∧ (v i).time + bits ((v (i+1)).mem d) ≤ (v (i+1)).time
  bill : ∀ i ≤ k, (v i).time = x.time +
    ∑ r ∈ Finset.range i, instructionCost (v r).mem (op r)

theorem Trace.receipt (h : Trace c P x p F b B t a y j) (e : Entry p F B t x.mem)
    (w : Tape n) : ∃ v op,
      Receipt c P x a p F b B t w (y w) (duration c m n (j w)) v op := by
  let k := elapsed c m n (j w)
  have first := h.front.physical (TapeRAM.tapeLaw_mem w)
  have last : y w ∈ (run P k (tapeOut a w)).support := by
    unfold k; rw [(h.endAt w).deterministic]; simp
  obtain ⟨v, path, start, mid, done⟩ := walk_via first last
  have early (i : ℕ) (hi : i ≤ cut n) : v i ∈ (run P i x).support := by
    have mem := path.reach 0 i (by omega)
    rw [Nat.zero_add, start] at mem
    exact mem
  have late (i : ℕ) (hi : i ≤ k) : v (cut n+i) ∈ (run P i (tapeOut a w)).support := by
    rw [← mid]; exact path.reach _ _ (by omega)
  have safe (i : ℕ) (hi : i ≤ cut n+k) : Safe c p F b B t x (v i) := by
    apply h.safe e
    rcases le_total i (cut n) with l | l
    · exact .inl ⟨i,l,early _ l⟩
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le l
      exact .inr ⟨w, r, by change r ≤ k; omega, late r (by omega)⟩
  let op := fun i => P[(v i).pc]?.getD .halt
  have each (i : ℕ) (hi : i < cut n+k) : WellFormed (v (i+1)) ∧ P[(v i).pc]? = some (op i) ∧
      (v (i+1)).time = (v i).time + instructionCost (v i).mem (op i) := by
    obtain ⟨well, instr, fetch, cost⟩ := charge (path i hi) (safe _ hi).live
    have eq : op i = instr := by simp [op, fetch]
    rw [eq]
    exact ⟨well, fetch, cost⟩
  refine ⟨v, op, path, start, mid, done, safe, ?_, fun i hi => (each i hi).2.1, ?_, ?_⟩
  · rintro (_|i) hi pos
    · contradiction
    · exact (each i hi).1
  · intro i hi d hit
    change i < cut n+k at hi
    have on := (safe i hi.le).live
    have fetch := (each i hi).2.1
    refine ⟨?_, WarmTargets.step_written on fetch hit (path i hi)⟩
    by_cases lt : i < cut n
    · exact (Finset.union_subset scratch_sub tape_sub)
        (h.front.writes i lt _ (early i lt.le) on _ fetch d hit)
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt lt)
      exact (h.endAt w).targets r (by change r < k; omega) _ (late r (by omega)) on _ fetch d hit
  · intro i hi
    induction i with
    | zero => simp [start]
    | succ i ih =>
      rw [(each i hi).2.2, ih (Nat.le_of_succ_le hi), Finset.sum_range_succ, Nat.add_assoc]

#print axioms Trace.receipt
end CVPRelease.HotSetup
