import ExactCVP.ReleaseShiftBlockPlaced

/-!
# Intermediate data at every physical prefix

Untouched cells need no width assumption. Every active operand fits the
working envelope, and a result of a binary arithmetic operation fits
twice that width. The final output tables have a sharper bound.
-/

namespace CVPRelease.ShiftBlock

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {W : Window} {P : Program} {s u v z : State} {i : Instr}
    {src base N w k L j r : ℕ} {A B C : HighBits.Edge N}

/-- A result bound for an actual targeted write, including a load or store. -/
theorem written_bits (live : u.halted = false) (fetched : P[u.pc]? = some i)
    (ok : ∀ a ∈ operands u.mem i, bits a ≤ (W.env 0).width)
    (hit : writeTarget u.mem i = some r) (stepMem : v ∈ (step P u).support) :
    bits (v.mem r) ≤ 2 * (W.env 0).width := by
  have lb : 1 ≤ (W.env 0).width := by simp [Window.env]
  by_cases rand : ∃ d, i = .randBit d
  · obtain ⟨d,rfl⟩ := rand
    obtain rfl : d = r := Option.some.inj hit
    simp only [step, FasterSVP.RAM.step, live, Bool.false_eq_true, ite_false, fetched] at stepMem
    obtain ⟨b,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp stepMem
    have small : bits (if b then (1 : ℤ) else 0) ≤ 1 := by cases b <;> decide
    simpa only [FasterSVP.RAM.State.advance, Finsupp.update_apply, ↓reduceIte] using
      small.trans (show 1 ≤ 2 * (W.env 0).width by omega)
  have no : ∀ a, i ≠ .randBit a := fun a e => rand ⟨a,e⟩
  have halt : i ≠ .halt := by rintro rfl; cases hit
  rw [step_deterministic P u i live fetched halt no] at stepMem
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp stepMem
  change bits ((i.exec u.pc u.mem).2 r) ≤ _
  have div (a b : ℤ) : bits (a / b) ≤ bits a := Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)
  cases i with
  | jmpPos | halt => cases hit
  | randBit a => exact False.elim (no a rfl)
  | const | add | sub | mul | ediv | emod | load | store =>
    simp only [writeTarget, Option.some.injEq] at hit
    rw [← hit]
    simp only [FasterSVP.RAM.Instr.exec, Finsupp.update_apply, ↓reduceIte]
    simp [operands] at ok
    first
    | omega
    | exact (bits_add_bound _ _ ok.1 ok.2).trans (by omega)
    | exact (bits_sub_bound _ _ ok.1 ok.2).trans (by omega)
    | exact (bits_mul_bound ..).trans (by omega)
    | exact (bits_emod_bound ..).trans (by omega)
    | exact (div _ _).trans (ok.1.trans (show (W.env 0).width ≤ 2 * (W.env 0).width by omega))

theorem Reads.prefix_words (h : Reads W P s k) (le : j ≤ k)
    (mem : v ∈ (run P j s).support) (r : ℕ) :
    v.mem r = s.mem r ∨ bits (v.mem r) ≤ 2 * (W.env 0).width := by
  induction j generalizing v with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp mem
    exact .inl rfl
  | succ j ih =>
    rw [run_add] at mem
    obtain ⟨u,hu,stepMem⟩ := (PMF.mem_support_bind_iff _ _ _).mp mem
    rw [run_one] at stepMem
    by_cases untouched : u.halted = false → ∀ i, P[u.pc]? = some i → writeTarget u.mem i ≠ some r
    · rw [step_outside P u v r untouched stepMem]
      exact ih (by omega) hu
    · push Not at untouched
      obtain ⟨live,i,fetch,hit⟩ := untouched
      exact .inr (written_bits live fetch (h j le u hu live i fetch) hit stepMem)

/-- Applies to each location, even if the caller began with very large
garbage in an output word or the control register. -/
theorem Placed.intermediate (h : Placed W L P s z k src base w A B C)
    (le : j ≤ k) (mem : v ∈ (run P j s).support) (r : ℕ) :
    v.mem r = s.mem r ∨ (r ∈ writes base N ∧ bits (v.mem r) ≤ 2 * (W.env 0).width) := by
  by_cases inFrame : r ∈ writes base N
  · exact (h.reads.prefix_words le mem r).imp_right (fun bound => ⟨inFrame,bound⟩)
  · exact .inl (h.frame j le v mem r inFrame)

/-- The sharper bound for the three physical cells of an ordered pair. -/
theorem Result.cell_bits {m : Memory} (res : Result src base w A B C m) (i j : Fin N) :
    bits (m (base+i.val*N+j.val)) ≤ edgeWidth w N ∧
    bits (m (base+N*N+i.val*N+j.val)) ≤ edgeWidth w N ∧
    bits (m (base+N*N+N*N+i.val*N+j.val)) ≤ edgeWidth w N := by
  rw [res.encoded.1 i j, res.encoded.2.1 i j, res.encoded.2.2 i j]
  obtain ⟨ha,hb,hc⟩ := height_spec (encode A B C) i j
  exact ⟨(Nat.size_le.mpr ha).trans res.heightBound, (Nat.size_le.mpr hb).trans res.heightBound,
    (Nat.size_le.mpr hc).trans res.heightBound⟩

theorem Result.output_bits {m : Memory} (res : Result src base w A B C m) :
    bits (m 35) ≤ edgeWidth w N ∧ bits (m 240) ≤ edgeWidth w N ∧
    bits (m 211) ≤ edgeWidth w N + 1 ∧ bits (m 214) ≤ edgeWidth w N + 4 ∧
    bits (m 249) ≤ width w N ∧ bits (m 218) ≤ width w N := by
  have hs := res.heightBound
  have pos : 0 < height (encode A B C) := Nat.succ_pos _
  obtain ⟨_,_,_,mult,reps⟩ := counter_bits hs
  rw [res.peak,res.outputs.height,res.outputs.side,res.outputs.denom,res.outputs.mult,
    res.outputs.reps,pad_eq,reps_eq pos]
  refine ⟨(Nat.size_le.mpr Nat.lt_log2_self).trans hs,(Setup.size_self _).trans hs,
    ?_,?_,mult,?_⟩
  · rw [Setup.bits_nat,Nat.size_pow]
    exact Nat.succ_le_succ (padArg_size hs)
  · rw [Setup.bits_nat,Nat.size_pow]
    omega
  · simpa using reps

#print axioms Placed.intermediate
#print axioms Result.cell_bits
#print axioms Result.output_bits

end CVPRelease.ShiftBlock
