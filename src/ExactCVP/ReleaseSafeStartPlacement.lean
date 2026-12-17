import ExactCVP.ReleaseSafeStartMemory

/-!
# Placement and sparse-zero boundary cases
-/

namespace CVPRelease.SafeStart

open LinftySVP.Algorithm (Program State loadBits run execute)
open LinftySVP.Algorithm.Structured (At fragment)
open LinftySVP.Layered.Main (Text lowered ctl)
open CVP.Parameters (Schedule)
open Spec (Basis cvpBits)

variable {m n : ℕ} {c : Schedule} {s : State}

/-- Insert the complete image after an arbitrary prefix. All control targets
are resolved at this PC, including those inside both caller arms. Only the
entry and image lengths contribute to the price of code addresses. -/
theorem entry_append (before after : Program) (yes no : Text)
    (B : Basis m n) (t : Fin m → ℚ) (schedule : 0 < n → 100000 ≤ c.q)
    (pc : s.pc = before.length) (mem : s.mem = loadBits (cvpBits B t)) (live : s.halted = false) :
    let H := before ++ code before.length c yes no ++ after
    let L := (cvpBits B t).length
    let k := entryTicks c m n L
    let b := endPC before.length yes no
    ∃ z, Entry H s z c B t yes no k ∧
      run H k s = PMF.pure z ∧ z.halted = false ∧ Ready c B t z.mem ∧
      z.pc = armPC before.length no (Regime.main c n) ∧
      At H z.pc (fragment ctl (lowered (if Regime.main c n then yes else no)) z.pc) ∧
      z.time ≤ s.time + timeBound c b L ∧ z.peak ≤ s.peak + budget c b L ∧
      ∀ fuel, run H (k+fuel) s = run H fuel z := by
  intro H L k b
  have place : At H s.pc (code s.pc c yes no) := by
    rw [pc]
    exact PublicCopy.placed_append before after (fun e => code e c yes no)
  obtain ⟨j, z, h⟩ := entry_placed B t schedule place mem live
  have eq : j = k := h.exact_ticks
  subst j
  refine ⟨z, h, h.law, h.live, h.ready, ?_, h.here, ?_, ?_, h.resume⟩
  · rw [h.pc, pc]
  · simpa only [pc] using h.time
  · simpa only [pc] using h.peak

/-- The empty input has two zero dimension words. Both stores are fetched,
charged, and executed even though neither changes the sparse high support. -/
theorem empty_stores (c : Schedule) (B : Basis 0 0) (t : Fin 0 → ℚ) :
    let P := fixed c
    let xs := cvpBits B t
    ∃ u v x y, execute P xs 102 = PMF.pure u ∧ u.pc = 94 ∧ Store P u v 390 0 ∧
      execute P xs 103 = PMF.pure v ∧ u.mem 390 = 0 ∧ v.mem 390 = 0 ∧
      execute P xs 108 = PMF.pure x ∧ x.pc = 94 ∧ Store P x y 391 0 ∧
      execute P xs 109 = PMF.pure y ∧ x.mem 391 = 0 ∧ y.mem 391 = 0 := by
  obtain ⟨z, _, h, _⟩ := empty_clock c B t
  have len : (cvpBits B t).length = 4 := Wire.cvpBits_zero_rows_length B t
  have count : (Input.fields B t).length = 2 := Input.fields_length B t
  let r₀ : Fin (Input.fields B t).length := ⟨0, by omega⟩
  let r₁ : Fin (Input.fields B t).length := ⟨1, by omega⟩
  obtain ⟨_, u, v, _, _, _, _, _, hu, pu, first, hv, _⟩ := h.entry.store_at r₀
  obtain ⟨_, x, y, _, _, _, _, _, hx, px, second, hy, _⟩ := h.entry.store_at r₁
  have old₀ := h.entry.clean_frontier (by rw [len]; change 102 ≤ 128; decide)
    (show u ∈ (execute (fixed c) (cvpBits B t)
      (storeTick (cvpBits B t).length (Input.fieldCount 0 0) r₀.val)).support by rw [hu]; simp)
    r₀.val le_rfl
  have old₁ := h.entry.clean_frontier (by rw [len]; change 108 ≤ 128; decide)
    (show x ∈ (execute (fixed c) (cvpBits B t)
      (storeTick (cvpBits B t).length (Input.fieldCount 0 0) r₁.val)).support by rw [hx]; simp)
    r₁.val le_rfl
  rw [len] at hu first hv hx second hy old₀ old₁
  exact ⟨u, v, x, y, hu, pu, first, hv, old₀ _ le_rfl, first.read,
    hx, px, second, hy, old₁ _ le_rfl, second.read⟩

end CVPRelease.SafeStart

#print axioms CVPRelease.SafeStart.entry_append
#print axioms CVPRelease.SafeStart.empty_stores
