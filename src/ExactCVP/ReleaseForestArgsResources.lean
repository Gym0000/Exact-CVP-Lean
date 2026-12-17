import ExactCVP.ReleaseForestArgsRun

/-! Explicit polynomial bounds on clock, prefix space and live data. -/

namespace CVPRelease.ForestArgs

open LinftySVP.Algorithm (bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open LinftySVP.Algorithm (Program State run run_add space WellFormed step run_support_extend)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm (constState step_const step_wellFormed space_update_zero_le
  peak_le_initial_plus_twice_elapsed)

variable {x : Args} {m : Mem} {P : Program} {s z : State}

/-- One common linear size parameter for the cubic charged-time bound. -/
def meter (x : Args) (pc : ℕ) := x.scale + ScalarBounds.bits pc

theorem meter_eq (x : Args) (pc : ℕ) :
    meter x pc = 40 + 2*x.n + x.l + x.d + x.a + x.i + x.b + x.f.size + pc.size := by
  rw [meter, x.scale_eq, ScalarBounds.bits_eq_size]

theorem cubic (x : Args) (pc : ℕ) : timeBudget x pc ≤ 139904 * (meter x pc)^3 := by
  let L := meter x pc
  have ge : 40 ≤ x.scale := by unfold Args.scale; omega
  have bound : L = x.scale + ScalarBounds.bits pc := rfl
  have sq : L ≤ L^2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_left L (by omega)
  have address : 1 + 3*(ScalarBounds.bits pc+10) ≤ 4*L^2 := by omega
  have data : x.width + (ScalarBounds.bits pc+10) + 3 ≤ 33*L := by unfold Args.width; omega
  calc
    timeBudget x pc ≤ (4*L^2+(33*L)^2) * (128*L) :=
      Nat.mul_le_mul (Nat.add_le_add address (Nat.pow_le_pow_left data 2))
        (Nat.mul_le_mul_left 128 (by omega))
    _ = 139904 * L^3 := by ring

theorem Args.depth_bits (x : Args) : x.j.size ≤ x.scale := by
  have b := ScalarBounds.size_mul
    (ScalarBounds.size_mul (show (24:ℕ).size ≤ 5 by decide) (Setup.size_self x.ell))
    (Setup.size_self x.i)
  have := x.ell_le
  exact (Nat.size_le_size (Nat.sub_le x.levels 1)).trans (b.trans (by unfold scale; omega))

theorem Header.frontier_bits (h : Header x m) :
    bits (m 113) ≤ 24*x.scale+1 := by
  rw [h.free]
  exact x.frontier_bits

/-- Every installed word fits the advertised data width, even words first
written by the last instruction of a straight-line block. -/
theorem Header.words (h : Header x m) (i : ℕ)
    (hi : (100 ≤ i ∧ i ≤ 103) ∨ i = 113 ∨ (116 ≤ i ∧ i ≤ 119)) : bits (m i) ≤ x.width := by
  rcases hi with ⟨lo,hi⟩ | rfl | ⟨lo,hi⟩
  · interval_cases i
    · rw [h.split, Setup.bits_nat]
      exact (Setup.size_self _).trans (by unfold Args.width Args.scale; omega)
    · rw [h.suffix, Setup.bits_nat]
      exact (Setup.size_self _).trans (by unfold Args.width Args.scale Args.tail; omega)
    · rw [h.inner, Setup.bits_nat]
      exact x.depth_bits.trans (by unfold Args.width; omega)
    · rw [h.records, Setup.bits_nat]
      exact x.arrivals_bits.trans (by unfold Args.width; omega)
  · exact h.frontier_bits.trans (by unfold Args.width Args.scale; omega)
  · interval_cases i
    · rw [h.limit, Setup.bits_nat]
      exact x.cap_bits.trans (by unfold Args.width; omega)
    · rw [h.used]; exact Nat.zero_le _
    · rw [h.base, Setup.bits_nat]
      unfold Args.width
      rw [x.scale_eq]
      omega
    · rw [h.remaining, Setup.bits_nat]
      exact x.reps_bits.trans (by unfold Args.width; omega)

private theorem well_after {k : ℕ} (ok : WellFormed s) (mem : z ∈ (run P k s).support) :
    WellFormed z := by
  induction k generalizing s with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp mem
    exact ok
  | succ k ih =>
    obtain ⟨v, hv, tail⟩ := (PMF.mem_support_bind_iff _ _ _).mp mem
    exact ih (step_wellFormed P s v ok hv) tail

/-- The first instruction erases the old count. The first peak therefore
already accounts for the updated sparse map, with no entry invariant. -/
theorem Returned.space_bound (h : Returned P s x z) (code : At P s.pc (image s.pc))
    (live : s.halted = false) :
    WellFormed z ∧ z.peak ≤ max s.peak (space s.mem) + 2 * (z.time - s.time) := by
  have first : P[s.pc]? = some (.const 117 0) := code 0 (by
    rw [image, LinftySVP.Algorithm.Structured.fragment_length, text_size]
    decide)
  let u := constState s 117 0
  have path := h.law
  have pos : 0 < ticks x := by rw [ticks_eq]; omega
  rw [← Nat.sub_add_cancel pos] at path
  change (step P s).bind (run P (ticks x-1)) = PMF.pure z at path
  rw [step_const P s 117 0 live first, PMF.pure_bind] at path
  have mem : z ∈ (run P (ticks x-1) u).support := by rw [show run P (ticks x-1) u = _ from path]; simp
  have well : WellFormed u := le_max_right _ _
  have peak : u.peak ≤ max s.peak (space s.mem) :=
    max_le_max le_rfl (space_update_zero_le s.mem 117)
  have time : u.time = s.time + 8 := rfl
  have bound := peak_le_initial_plus_twice_elapsed P _ u z well mem
  exact ⟨well_after well mem, by omega⟩

theorem Returned.resources (h : Returned P s x z) (code : At P s.pc (image s.pc))
    (live : s.halted = false) {k : ℕ} {u : State} (hk : k ≤ ticks x)
    (hu : u ∈ (run P k s).support) :
    u.time ≤ s.time + 139904 * (meter x s.pc)^3 ∧
    u.peak ≤ max s.peak (space s.mem) + 2*timeBudget x s.pc := by
  obtain ⟨t, ht, tail⟩ := run_support_extend P s u hk hu
  rw [h.law, PMF.mem_support_pure_iff] at ht
  subst t
  have peak := (h.space_bound code live).2
  have mono := (FasterSVP.RAM.run_mono P _ u z tail).2
  have time := h.time
  exact ⟨(h.prefixes hk hu).2.1.trans (Nat.add_le_add_left (cubic _ _) _), by omega⟩

end CVPRelease.ForestArgs
