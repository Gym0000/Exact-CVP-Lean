import ExactCVP.ReleaseCorrFrameBody

/-!
# From instruction assertions to the real placed write prefix

The host may contain arbitrary code outside the resident fragment.
`Returned.inside` supplies confinement of the PC up to the return clock.
No prefix of a new run is substituted for a prefix of the given one.
-/

namespace CVPRelease.CorrFrame

open LinftySVP.Algorithm (Memory Instr Program State run deterministicState)
open LinftySVP.Algorithm.Structured (At)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget WritePrefix)
open Correction (Ready Returned count code code_length code_bank relocate shift)
open CVPBase.Distance.Rows (Layout)

variable {e j k : ℕ} {s z y : State} {P : Program}

namespace Arena

/-- A relative assertion interpreted at an absolute PC. -/
def Holds (a : Arena) (e : ℕ) (s : State) : Prop :=
  a.Fixed s.mem ∧ a.need (s.pc - e) s.mem

private theorem relocate_step (p e : ℕ) (u : Memory) (i : Instr) :
    (shift e i).exec (e+p) u = (e+(i.exec p u).1, (i.exec p u).2) ∧
    writeTarget u (shift e i) = writeTarget u i := by
  cases i <;> simp [shift, FasterSVP.RAM.Instr.exec, writeTarget, Nat.add_assoc]
  split <;> rfl

variable {a : Arena}

/-- The fetch and successor are those of the public costed machine. -/
theorem fetch (place : At P e (code e)) (low : e ≤ y.pc) (high : y.pc < e+120)
    (h : a.Holds e y) :
    ∃ i, P[y.pc]? = some i ∧ i ≠ .halt ∧ (∀ d, i ≠ .randBit d) ∧
      (∀ d, writeTarget y.mem i = some d → d ∈ a.core) ∧
      a.Holds e (deterministicState y i) := by
  obtain ⟨p, pc⟩ := Nat.exists_eq_add_of_le low
  have lt : p < (code 0).length := by rw [code_length]; omega
  let op := (code 0)[p]
  have get : (code 0)[p]? = some op := List.getElem?_eq_getElem lt
  have get' : (code e)[p]? = some (shift e op) := by
    rw [relocate e, List.getElem?_map, get]; rfl
  have bank := List.all_eq_true.mp (code_bank e) _ (List.mem_of_getElem? get')
  have clean : shift e op ≠ .halt ∧ ∀ d, shift e op ≠ .randBit d := by
    generalize shift e op = i at bank ⊢
    exact ⟨by rintro rfl; contradiction, fun _ => by rintro rfl; contradiction⟩
  have rule := a.checked p op get
  rw [Nat.zero_add] at rule
  have pre := h.2
  rw [pc, Nat.add_sub_cancel_left] at pre
  obtain ⟨safe, post⟩ := rule y.mem h.1 pre
  obtain ⟨effect, dest⟩ := relocate_step p e y.mem op
  refine ⟨shift e op, ?_, clean.1, clean.2, dest.symm ▸ safe, ?_⟩
  · rw [pc, place p (by rw [code_length]; omega), get']
  · change a.Fixed ((shift e op).exec y.pc y.mem).2 ∧
      a.need (((shift e op).exec y.pc y.mem).1-e) ((shift e op).exec y.pc y.mem).2
    rw [pc, effect, Nat.add_sub_cancel_left]
    exact ⟨a.fixed_step h.1 p safe, post⟩

/-- The last clock is included, even when the host immediately resumes at it. -/
theorem holds_during (place : At P e (code e)) (start : a.Holds e s)
    (inside : ∀ r < k, ∀ v ∈ (run P r s).support, e ≤ v.pc ∧ v.pc < e+120 ∧ v.halted = false)
    (le : j ≤ k) (hy : y ∈ (run P j s).support) : a.Holds e y := by
  induction j generalizing y with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact start
  | succ j ih =>
    rw [LinftySVP.Algorithm.run_add] at hy
    obtain ⟨v, hv, step⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    obtain ⟨lo, hi, live⟩ := inside j le v hv
    obtain ⟨i, get, nh, nr, _, next⟩ := fetch place lo hi (ih (by omega) hv)
    rw [LinftySVP.Algorithm.run_one, LinftySVP.Algorithm.step_deterministic P v i live get nh nr,
      PMF.mem_support_pure_iff] at step
    exact step.symm ▸ next

theorem writePrefix (place : At P e (code e)) (start : a.Holds e s)
    (inside : ∀ r < k, ∀ v ∈ (run P r s).support, e ≤ v.pc ∧ v.pc < e+120 ∧ v.halted = false) :
    WritePrefix P s k a.core := by
  intro j hj v hv _ op found d hit
  obtain ⟨lo, hi, _⟩ := inside j hj v hv
  obtain ⟨i, get, _, _, safe, _⟩ := fetch place lo hi (holds_during place start inside hj.le hv)
  rw [get, Option.some.injEq] at found
  subst op
  exact safe d hit

end Arena

variable {m n base cp up cap : ℕ} {l : Layout}
    {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c : Fin n → ℤ}
    {us : List (Fin n → ℤ)}

/-- Sharpen an existing resident return without any extra hypothesis on
the fuel, the initial peak, or the value of a scratch word. -/
theorem body_prefix (place : At P s.pc (code s.pc))
    (h : Ready B t c us l base cp up s.mem)
    (r : Returned P s B t c us l base cp up cap k z) :
    WritePrefix P s k (bodyWrites base (count us) n l.coeff cp) := by
  apply Arena.writePrefix (a := arena h) place _ r.inside
  refine ⟨fixed_of_ready h, ?_⟩
  rw [Nat.sub_self]
  exact ⟨h.input.source.header.cols, h.input.source.header.coeff, trivial⟩

end CVPRelease.CorrFrame

#print axioms CVPRelease.CorrFrame.Arena.holds_during
#print axioms CVPRelease.CorrFrame.body_prefix
