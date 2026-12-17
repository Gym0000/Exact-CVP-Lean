import ExactCVP.ReleaseInputPath

/-!
# Returning from the raw bit image

The digits of every complete record fit in the original input. This supplies
the width parameter of the charged parser for arbitrary bit streams. A stream
may end in an incomplete record, in which case the committed prefix is usable
and the status is zero. No condition on the dimensions is tested here.
-/

namespace CVPRelease.Input

open CVPBase CVPBase.Encoding CVPBase.RAM
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.Structured (SameOutside)
open RSA.RAM.Lib (WordsAt)

variable {P : LinftySVP.Algorithm.Program} {s z : LinftySVP.Algorithm.State}
  {xs tail : List Bool} {fs : List Signed} {zs : List ℤ} {j : ℕ}

/-- A field cannot have more digits than the entire packed list. -/
theorem digits_le_pack (fs : List Signed) (f : Signed) (hf : f ∈ fs) :
    f.digits.length ≤ (pack fs).length := by
  induction fs with
  | nil => simp at hf
  | cons a rest ih =>
    rw [pack_cons, List.length_append, Signed.wire_length]
    rcases List.mem_cons.mp hf with rfl | h
    · omega
    · exact (ih h).trans (Nat.le_add_left ..)

/-- The output, protected input, writes and costs refer to one and the same
live state. The entry may have any program counter and accumulated counters. -/
structure Returned (P : LinftySVP.Algorithm.Program) (s : LinftySVP.Algorithm.State)
    (xs tail : List Bool) (zs : List ℤ) (j : ℕ) (z : LinftySVP.Algorithm.State) : Prop where
  law : LinftySVP.Algorithm.run P j s = PMF.pure z
  pc : z.pc = s.pc + 88
  live : z.halted = false
  result : IntegerInput.Result xs tail zs z.mem
  writes : WritePrefix P s j (Finset.range (Relocate.limit xs.length))
  duration : j ≤ IntegerInput.steps xs.length
  time : z.time ≤ s.time + j * IntegerInput.rate s.pc xs.length xs.length
  well : LinftySVP.Algorithm.WellFormed z
  peak : z.peak ≤ max s.peak (LinftySVP.Algorithm.space s.mem) + 2 * (z.time - s.time)

namespace Returned

theorem frame (h : Returned P s xs tail zs j z) :
    SameOutside (Finset.range (Relocate.limit xs.length)) s.mem z.mem :=
  h.writes.frame j le_rfl z (by rw [h.law]; simp)

theorem words (h : Returned P s xs tail zs j z) : WordsAt z.mem 30 zs :=
  fun i => h.result.table i.val _ (List.getElem?_eq_getElem i.isLt)

theorem read (h : Returned P s xs tail zs j z) :
    IntegerInput.observe z.mem = zs ∧ Relocate.observe (Relocate.base xs.length) z.mem = xs :=
  ⟨h.result.read, h.result.saved.read⟩

theorem resume (h : Returned P s xs tail zs j z) (fuel : ℕ) :
    LinftySVP.Algorithm.run P (j + fuel) s = LinftySVP.Algorithm.run P fuel z :=
  continue_run h.law fuel

end Returned

/-- The first fetched instruction only tests the length. Its advance records the
space of the original image even if the incoming peak counter was too low. -/
private theorem peak_after_test
    (place : LinftySVP.Algorithm.Structured.At P s.pc (code s.pc))
    (live : s.halted = false) (pc : z.pc = s.pc + 88)
    (law : LinftySVP.Algorithm.run P j s = PMF.pure z) :
    LinftySVP.Algorithm.WellFormed z ∧
    z.peak ≤ max s.peak (LinftySVP.Algorithm.space s.mem) + 2 * (z.time - s.time) := by
  cases j with
  | zero =>
    have same : z = s := (PMF.mem_support_pure_iff _ _).mp
      (show z ∈ (LinftySVP.Algorithm.run P 0 s).support by rw [law]; simp)
    subst z
    omega
  | succ k =>
    let i : LinftySVP.Algorithm.Instr := .jmpPos 0 (s.pc + 3)
    let v := LinftySVP.Algorithm.deterministicState s i
    have fetch : P[s.pc]? = some i := place 0 (by rw [code_length]; decide)
    have first : LinftySVP.Algorithm.step P s = PMF.pure v :=
      LinftySVP.Algorithm.step_deterministic P s i live fetch (by simp [i]) (by simp [i])
    change (LinftySVP.Algorithm.step P s).bind (LinftySVP.Algorithm.run P k) = _ at law
    rw [first, PMF.pure_bind] at law
    have supported : z ∈ (LinftySVP.Algorithm.run P k v).support := by rw [law]; simp
    have hv : LinftySVP.Algorithm.WellFormed v := le_max_right _ _
    have paid : s.time ≤ v.time := Nat.le_add_right _ _
    refine ⟨run_wellFormed hv supported, ?_⟩
    exact (LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed P k v z hv supported).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left paid _)) v.peak)

/-- The host may start at any address. Only the actual tagged input image is
needed. The proof parameters describing its fields are absent from the code. -/
theorem placed_run (place : LinftySVP.Algorithm.Structured.At P s.pc (code s.pc))
    (mem : s.mem = LinftySVP.Algorithm.loadBits xs) (live : s.halted = false)
    (wire : xs = pack fs ++ tail) (ending : tail = [] ∨ Truncated tail) :
    ∃ j z, Returned P s xs tail (fs.map Signed.integer) j z := by
  have small : ∀ f ∈ fs, f.digits.length ≤ xs.length := by
    intro f hf
    rw [wire, List.length_append]
    exact (digits_le_pack fs f hf).trans (Nat.le_add_right ..)
  obtain ⟨u, j, ticks, path, res⟩ := IntegerInput.path_run (placed place) wire ending small
  obtain ⟨z, law, pc, out, running, pay⟩ := path_run_old path (s := s) rfl mem live
  obtain ⟨well, peak⟩ := peak_after_test place live pc law
  exact ⟨j, z, law, pc, running, out.symm ▸ res, path_writes path rfl mem live,
    ticks, pay, well, peak⟩

/-- The public machine begins with exactly its own initialization of the raw bits. -/
abbrev Loaded (P : LinftySVP.Algorithm.Program) (xs tail : List Bool)
    (zs : List ℤ) (j : ℕ) (z : LinftySVP.Algorithm.State) : Prop :=
  Returned P (LinftySVP.Algorithm.init (LinftySVP.Algorithm.loadBits xs)) xs tail zs j z

/-- A single polynomial for duration, charged time and sparse peak at PC zero. -/
def budget (n : ℕ) : ℕ := 17763 * (n + 1)^2

theorem budget_rate : CVP.Parameters.HasRate (fun _ n => budget n) 0 :=
  CVP.Parameters.HasRate.poly 17763 2 (fun _ _ => le_rfl)

theorem time_bound (n : ℕ) :
    IntegerInput.steps n * IntegerInput.rate 0 n n ≤ 8880 * (n + 1)^2 := by
  have price : IntegerInput.rate 0 n n ≤ 240 * (n + 1) := by
    change 32 + 16 * (7 + n.size + 6 + n) ≤ _
    have : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  have ticks : IntegerInput.steps n ≤ 37 * (n + 1) := by unfold IntegerInput.steps; omega
  exact (Nat.mul_le_mul ticks price).trans_eq (by ring)

/-- Explicit estimates in terms of raw bits alone. The linear step bound is
also available as `Returned.duration`. -/
theorem Loaded.bounds (h : Loaded P xs tail zs j z) :
    j ≤ budget xs.length ∧ z.time ≤ 8880 * (xs.length + 1)^2 ∧ z.peak ≤ budget xs.length := by
  have cost : z.time ≤ j * IntegerInput.rate 0 xs.length xs.length := by
    simpa only [LinftySVP.Algorithm.init, FasterSVP.RAM.init, Nat.zero_add] using h.time
  have time := cost.trans ((Nat.mul_le_mul_right _ h.duration).trans (time_bound xs.length))
  have peak := h.peak
  simp only [LinftySVP.Algorithm.init, FasterSVP.RAM.init, LinftySVP.Algorithm.space,
    max_self, Nat.sub_zero] at peak
  have space := LinftySVP.Algorithm.space_loadBits_le xs
  have ticks := h.duration
  unfold IntegerInput.steps at ticks
  unfold budget
  refine ⟨?_, time, ?_⟩
  · nlinarith
  · unfold LinftySVP.Algorithm.space at space
    omega

/-- The space, time, and write guarantees hold throughout execution, including
the relocation loop before the input and output have reached their final homes. -/
theorem Loaded.prefix_bounds (h : Loaded P xs tail zs j z) {k : ℕ} (le : k ≤ j)
    {v : LinftySVP.Algorithm.State} (hv : v ∈ (LinftySVP.Algorithm.execute P xs k).support) :
    v.halted = false ∧ k ≤ 20 * xs.length + 37 ∧ v.time ≤ 8880 * (xs.length + 1)^2 ∧
      LinftySVP.Algorithm.space v.mem ≤ v.peak ∧ v.peak ≤ budget xs.length ∧
      SameOutside (Finset.range (Relocate.limit xs.length))
        (LinftySVP.Algorithm.loadBits xs) v.mem := by
  let s := LinftySVP.Algorithm.init (LinftySVP.Algorithm.loadBits xs)
  change v ∈ (LinftySVP.Algorithm.run P k s).support at hv
  obtain ⟨u, hu, tailRun⟩ := LinftySVP.Algorithm.run_support_extend P s v le hv
  have law : LinftySVP.Algorithm.run P j s = PMF.pure z := h.law
  rw [law, PMF.mem_support_pure_iff] at hu
  subst u
  obtain ⟨time, peak⟩ := FasterSVP.RAM.run_mono P (j - k) v z tailRun
  obtain ⟨_, cost, storage⟩ := h.bounds
  refine ⟨?_, le.trans h.duration, time.trans cost,
    run_wellFormed (LinftySVP.Algorithm.init_wellFormed _) hv,
    peak.trans storage, h.writes.frame k le v hv⟩
  cases stop : v.halted with
  | false => rfl
  | true =>
    rw [LinftySVP.Algorithm.run_halted P _ _ stop, PMF.mem_support_pure_iff] at tailRun
    have := h.live
    rw [tailRun, stop] at this
    contradiction

/-- Every bit string has a complete prefix and an empty or truncated remainder. -/
theorem raw_run (place : LinftySVP.Algorithm.Structured.At P 0 loader) (xs : List Bool) :
    ∃ fs tail j z, xs = pack fs ++ tail ∧ (tail = [] ∨ Truncated tail) ∧
      Loaded P xs tail (fs.map Signed.integer) j z := by
  obtain ⟨fs, tail, wire, ending⟩ := decompose xs
  obtain ⟨j, z, h⟩ := placed_run
    (s := LinftySVP.Algorithm.init (LinftySVP.Algorithm.loadBits xs)) place rfl rfl wire ending
  exact ⟨fs, tail, j, z, wire, ending, h⟩

/-- All integer lists, including the empty list and arbitrarily large signed values. -/
theorem encode_run (place : LinftySVP.Algorithm.Structured.At P 0 loader) (zs : List ℤ) :
    ∃ j z, Loaded P (encode zs) [] zs j z := by
  simpa only [integers_ofInt] using placed_run
    (s := LinftySVP.Algorithm.init (LinftySVP.Algorithm.loadBits (encode zs)))
    (fs := zs.map Signed.ofInt) (tail := []) place rfl rfl (by simp [encode]) (Or.inl rfl)

/-- On truncation the partial field contributes no integer. The saved bits
still include the rejected suffix. -/
theorem truncated_run (place : LinftySVP.Algorithm.Structured.At P 0 loader) (zs : List ℤ)
    (bad : Truncated tail) :
    ∃ j z, Loaded P (encode zs ++ tail) tail zs j z ∧ z.mem 9 = 0 ∧
      z.mem 11 = ↑zs.length ∧ IntegerInput.observe z.mem = zs := by
  obtain ⟨j, z, h⟩ := placed_run
    (s := LinftySVP.Algorithm.init (LinftySVP.Algorithm.loadBits (encode zs ++ tail)))
    (fs := zs.map Signed.ofInt) place rfl rfl rfl (Or.inr bad)
  rw [integers_ofInt] at h
  exact ⟨j, z, h, h.result.status.trans (ite_eq_right bad.1), h.result.count, h.result.read⟩

end CVPRelease.Input

#print axioms CVPRelease.Input.placed_run
#print axioms CVPRelease.Input.Loaded.bounds
#print axioms CVPRelease.Input.Loaded.prefix_bounds
#print axioms CVPRelease.Input.raw_run
#print axioms CVPRelease.Input.encode_run
#print axioms CVPRelease.Input.truncated_run
