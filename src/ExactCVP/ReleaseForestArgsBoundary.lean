import ExactCVP.ReleaseForestArgsRecursion

/-!
# Kernel checks and placed calls on arbitrary dirty memory

The host enters at address three with a nonzero clock and has a random
continuation. Only the eight input ports are overwritten in each fixture.
-/

namespace CVPRelease.ForestArgs

open LinftySVP.Algorithm (bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open LinftySVP.Algorithm (Program State run run_add space WellFormed step run_support_extend)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm (init)

namespace Boundary

def host : Program := [.halt, .halt, .halt] ++ (image 3 ++ [.randBit 139, .halt])

theorem host_at : At host 3 (image 3) := (At.self host).right.left

/-- Test harness only. There is no overwrite of scratch or high words. -/
noncomputable def load (x : Args) (dirty : Mem) : Mem :=
  let m := (dirty.update 140 x.n).update 141 x.l
  let m := (m.update 142 x.d).update 143 x.a
  let m := (m.update 144 x.i).update 145 x.b
  (m.update 146 x.f).update 147 x.aux.toNat

noncomputable def start (x : Args) (dirty : Mem) : State :=
  {init (load x dirty) with pc := 3, time := 73}

theorem ports (x : Args) (dirty : Mem) : Input x (start x dirty).mem := by
  change Input x (load x dirty)
  constructor <;> simp [load, Finsupp.update_apply]

theorem untouched (x : Args) (dirty : Mem) (k : ℕ) (hk : k < 140 ∨ 147 < k) :
    (start x dirty).mem k = dirty k := by
  change load x dirty k = _
  simp [load, Finsupp.update_apply, show k ≠ 140 by omega, show k ≠ 141 by omega,
    show k ≠ 142 by omega, show k ≠ 143 by omega, show k ≠ 144 by omega,
    show k ≠ 145 by omega, show k ≠ 146 by omega, show k ≠ 147 by omega]

theorem placed_dirty (x : Args) (dirty : Mem) (v : x.Valid) :
    ∃ z, Returned host (start x dirty) x z ∧ z.pc = 90 ∧ host[z.pc]? = some (.randBit 139) ∧
      ∀ k, 256 < k → z.mem k = dirty k := by
  obtain ⟨z, h⟩ := placed (P := host) (s := start x dirty) host_at rfl v (ports x dirty)
  have pc : z.pc = 90 := h.pc
  refine ⟨z, h, pc, ?_, fun k hk => (h.high k hk).trans (untouched x dirty k (by omega))⟩
  rw [pc]
  rfl

/-- At the same rank and index the two modes must disagree on repetitions.
In particular, testing rank equality would give the wrong result. -/
theorem equal_ranks (dirty : Mem) :
    let o := listArgs 1 0 1 1 300
    let a := emitArgs 1 1 1 300
    ∃ u v, run host 139 (start o dirty) = PMF.pure u ∧
      run host 139 (start a dirty) = PMF.pure v ∧
      u.mem 102 = 23 ∧ u.mem 103 = 32 ∧ u.mem 116 = 32 ∧
      u.mem 119 = 224 ∧ v.mem 119 = 320 ∧ u.mem 113 = 7468 ∧ v.mem 113 = 10540 ∧
      u.mem 299 = dirty 299 ∧ v.mem 300 = dirty 300 ∧ v.mem 10540 = dirty 10540 := by
  intro o a
  obtain ⟨u, hu, _, _, pu⟩ := placed_dirty o dirty (list_valid (by decide) (by decide))
  obtain ⟨v, hv, _, _, pv⟩ := placed_dirty a dirty (emit_valid (by decide))
  have ho := hu.law
  have ha := hv.law
  rw [show ticks o = 139 by decide +kernel] at ho
  rw [show ticks a = 139 by decide +kernel] at ha
  refine ⟨u, v, ho, ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, pu _ (by decide), pv _ (by decide),
    pv _ (by decide)⟩
  all_goals
    first | rw [hu.result.inner] | rw [hu.result.records] | rw [hu.result.limit]
          | rw [hu.result.remaining] | rw [hv.result.remaining] | rw [hu.result.free]
          | rw [hv.result.free]
    decide +kernel

/-- No coordinate cell is reserved at rank zero, even with 288 pending
trees. The zero-index correction is exercised on the same physical path. -/
theorem zero_rank_index (dirty : Mem) :
    let x := emitArgs 1 0 0 257
    ∃ z, run host 127 (start x dirty) = PMF.pure z ∧ z.halted = false ∧
      z.mem 100 = 0 ∧ z.mem 101 = 0 ∧ z.mem 102 = 0 ∧ z.mem 103 = 16 ∧
      z.mem 113 = 257 ∧ z.mem 116 = 16 ∧ z.mem 117 = 0 ∧ z.mem 118 = 257 ∧
      z.mem 119 = 288 ∧ z.mem 257 = dirty 257 := by
  intro x
  obtain ⟨z, zrun, _, _, keep⟩ := placed_dirty x dirty (emit_valid (by decide))
  have h := zrun.result
  have law := zrun.law
  rw [show ticks x = 127 by decide +kernel] at law
  refine ⟨z, law, zrun.live, ?_⟩
  rw [h.split, h.suffix, h.inner, h.records, h.free, h.limit, h.used, h.base, h.remaining,
    keep 257 (by decide)]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide +kernel, rfl⟩

/-- Exact split equality and zero suffix. Large counts are data, never fuel. -/
theorem full_split (dirty : Mem) :
    let x := listArgs 15 1 0 2 (2^200)
    ∃ z, run host 461 (start x dirty) = PMF.pure z ∧
      z.mem 24 = 5 ∧ z.mem 25 = 3 ∧ z.mem 100 = 1 ∧ z.mem 101 = 0 ∧
      z.mem 102 = 239 ∧ z.mem 103 = 2^26 ∧ z.mem 116 = 2^31 ∧ z.mem 119 = 672 ∧
      z.mem 113 = 2^200 + 672 * 2^31 * 15 ∧ z.mem (2^200-1) = dirty (2^200-1) := by
  intro x
  obtain ⟨z, zrun, _, _, keep⟩ := placed_dirty x dirty (list_valid (by decide) (by decide))
  have h := zrun.result
  have law := zrun.law
  rw [show ticks x = 461 by decide +kernel] at law
  refine ⟨z, law, ?_⟩
  rw [h.log, h.pad, h.split, h.suffix, h.inner, h.records, h.limit, h.remaining, h.free,
    keep (2^200-1) (by decide)]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, rfl⟩

/-- The auxiliary formula uses the original rank for the logarithm and
padding, and the smaller current rank for the records and vector width. -/
theorem reduced_rank (dirty : Mem) :
    let x := emitArgs 8 3 2 300
    ∃ z, run host 238 (start x dirty) = PMF.pure z ∧
      z.mem 24 = 4 ∧ z.mem 25 = 2 ∧ z.mem 101 = 3 ∧ z.mem 102 = 191 ∧
      z.mem 103 = 2048 ∧ z.mem 116 = 2048 ∧ z.mem 119 = 1024 ∧ z.mem 113 = 6291756 ∧
      matrixSize z.mem = 0 ∧ z.mem 6291755 = dirty 6291755 := by
  intro x
  obtain ⟨z, zrun, _, _, keep⟩ := placed_dirty x dirty (emit_valid (by decide))
  have law := zrun.law
  have h := zrun.result
  rw [show ticks x = 238 by decide +kernel] at law
  refine ⟨z, law, ?_⟩
  rw [h.log, h.pad, h.suffix, h.inner, h.records, h.limit, h.remaining, h.free,
    h.toHeader.matrix_eq, keep 6291755 (by decide)]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, rfl⟩

theorem logarithm_boundary :
    Regime.logarithm 8 = 4 ∧ Regime.pad 8 = 2 ∧
    Regime.logarithm 9 = 5 ∧ Regime.pad 9 = 2 := by decide +kernel

def tall : Spec.Basis 1 1 := fun _ _ => RationalChart.Exact.integer 1024

/-- At original rank one the sole window has radius 256.
A column of length 1024 forces the first cut to be empty. -/
theorem first_window :
    (Projector.step tall 1 1).index = 1 ∧ (Projector.step tall 1 1).cut.val = 0 := by
  decide +kernel

theorem unchanged_rank_call :
    ∃ u, (Projector.step tall 1 1).variance = some u ∧
      nextArgs tall 1 u 1 300 = emitArgs 1 1 (Projector.step tall u 1).index 300 ∧
      (nextArgs tall 1 u 1 300).reps = 320 := by
  obtain ⟨u, hv, he, _, hr⟩ := first_zero_cut tall (fun _ => 0) 1 first_window.2 (by decide) 300
  exact ⟨u, hv, he, hr⟩

end Boundary
end CVPRelease.ForestArgs
