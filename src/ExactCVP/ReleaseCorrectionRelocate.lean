import ExactCVP.ReleaseCorrectionBounds

/-! # Uniform duration and returned memory across all code addresses -/

namespace CVPRelease.Correction

open LinftySVP.Algorithm (Program State Memory Instr run deterministicState)
open LinftySVP.Algorithm.Structured (At)
open CVPBase.Distance.Rows (Layout)

variable {m n base cp up cap k e j : ℕ} {P : Program} {s z v : State} {l : Layout}
    {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c : Fin n → ℤ}
    {us : List (Fin n → ℤ)} {u : Memory}

/-- Only the absolute destinations change under translation. -/
def shift (e : ℕ) : Instr → Instr
  | .jmpPos a b => .jmpPos a (e+b)
  | i => i

theorem relocate (e : ℕ) : code e = (code 0).map (shift e) := rfl

private theorem pair_step {i : Instr} (pc : v.pc = e+s.pc) (mem : v.mem = s.mem) :
    (deterministicState v (shift e i)).pc = e+(deterministicState s i).pc ∧
    (deterministicState v (shift e i)).mem = (deterministicState s i).mem := by
  change ((shift e i).exec v.pc v.mem).1 = e+(i.exec s.pc s.mem).1 ∧
    ((shift e i).exec v.pc v.mem).2 = (i.exec s.pc s.mem).2
  rw [pc, mem]
  cases i <;> simp [shift, FasterSVP.RAM.Instr.exec, Nat.add_assoc]
  split <;> rfl

private theorem shift_run (r : Returned (code 0) s B t c us l base cp up cap k z)
    (start : s.pc = 0) (mem : v.mem = s.mem) (live : v.halted = false) (le : j ≤ k) :
    ∃ a b, run (code 0) j s = PMF.pure a ∧ run (image v.pc) j v = PMF.pure b ∧
      b.pc = v.pc+a.pc ∧ b.mem = a.mem ∧ b.halted = false := by
  induction j with
  | zero => exact ⟨s, v, rfl, rfl, by rw [start, Nat.add_zero], mem, live⟩
  | succ j ih =>
    obtain ⟨a, b, ra, rb, pc, data, running⟩ := ih (by omega)
    obtain ⟨_, bound, go⟩ := r.inside j le a (by rw [ra]; simp)
    have lt : a.pc < (code 0).length := by rw [code_length]; omega
    let i := (code 0)[a.pc]
    have get : (code 0)[a.pc]? = some i := List.getElem?_eq_getElem lt
    have bank := List.all_eq_true.mp (code_bank 0) i (List.mem_of_getElem? get)
    have clean : i ≠ .halt ∧ ∀ d, i ≠ .randBit d := by
      generalize i = op at bank ⊢
      exact ⟨by rintro rfl; contradiction, fun _ => by rintro rfl; contradiction⟩
    have fetch : (image v.pc)[b.pc]? = some (shift v.pc i) := by
      have pos : b.pc = v.pc+a.pc := pc
      -- The run at zero has no padding. Use a placed image for the shifted PC.
      rw [pos, image_at v.pc _ (by rw [code_length]; omega), relocate v.pc, List.getElem?_map, get]
      rfl
    refine ⟨deterministicState a i, deterministicState b (shift v.pc i), ?_, ?_,
      (pair_step pc data).1, (pair_step pc data).2, rfl⟩
    · rw [Input.continue_run ra, LinftySVP.Algorithm.run_one,
        LinftySVP.Algorithm.step_deterministic _ _ i go get clean.1 clean.2]
    · have ok : shift v.pc i ≠ .halt ∧ ∀ d, shift v.pc i ≠ .randBit d := by
        generalize i = op at clean ⊢
        cases op <;> first | exact clean | simp [shift]
      rw [Input.continue_run rb, LinftySVP.Algorithm.run_one,
        LinftySVP.Algorithm.step_deterministic _ _ _ running fetch ok.1 ok.2]

/-- The instruction count and memory are independent of *both* the host
and the entry PC. The exact return clocks may depend on the addressing. -/
theorem addressable (h : Ready B t c us l base cp up u) (fuel : u (base+count us+8) = ↑cap) :
    ∃ k out, ∀ s : State, s.mem = u → s.halted = false →
      ∃ z : State, z.mem = out ∧ ∀ P, At P s.pc (code s.pc) →
        Returned P s B t c us l base cp up cap k z := by
  let a : State := ⟨0, u, false, 0, 0⟩
  obtain ⟨k, z, r⟩ := placed_run (s := a) (At.self (code 0)) rfl h fuel
  refine ⟨k, z.mem, fun s mem live => ?_⟩
  obtain ⟨j, y, hosts⟩ := uniform (s := s) (cap := cap) live (by rw [mem]; exact h)
    (by rw [mem]; exact fuel)
  have b := hosts _ (image_at s.pc)
  have eq : j = k := by
    rcases lt_trichotomy j k with lt | same | gt
    · obtain ⟨v, w, av, bw, pc, _⟩ := shift_run r rfl mem live lt.le
      obtain rfl := pure_eq (bw.symm.trans b.law)
      have := (r.inside j lt v (by rw [av]; simp)).2.1
      have := b.pc
      have zero : a.pc = 0 := rfl
      omega
    · exact same
    · obtain ⟨v, w, av, bw, pc, _⟩ := shift_run r rfl mem live (le_refl k)
      obtain rfl := pure_eq (av.symm.trans r.law)
      have := (b.inside k gt w (by rw [bw]; simp)).2.1
      have := r.pc
      omega
  subst j
  obtain ⟨v, w, av, bw, _, data, _⟩ := shift_run r rfl mem live (le_refl k)
  obtain rfl := pure_eq (av.symm.trans r.law)
  obtain rfl := pure_eq (bw.symm.trans b.law)
  exact ⟨_, data, hosts⟩

end CVPRelease.Correction

#print axioms CVPRelease.Correction.addressable
