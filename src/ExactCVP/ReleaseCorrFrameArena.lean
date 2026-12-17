import ExactCVP.ReleaseCorrection

/-!
# The correction write set

The four stores in the loop write the fuel word, a candidate coordinate,
a score, and a current coordinate. The caller also spills register 28.
The two table registers and the saved descriptor stay outside this set.
-/

namespace CVPRelease.CorrFrame

open LinftySVP.Algorithm (Memory Instr Program)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)
open CVPBase.Distance.Rows (Layout)
open Correction (Ready count)

/-- Direct destinations exclude the permanent table address and length. -/
def bank : Finset ℕ := Finset.range 30 \ {26, 27}

/-- The noncontiguous write set of the resident loop, without the spill. -/
def bodyWrites (base N n dst cp : ℕ) : Finset ℕ :=
  bank ∪ Finset.Ico base (base+N) ∪ {base+N+8} ∪
    Finset.Ico dst (dst+N*n) ∪ Finset.Ico cp (cp+n)

/-- The write set of all 132 instructions, including both control words. -/
def footprint (base N n dst cp : ℕ) : Finset ℕ :=
  insert (base+N+9) (bodyWrites base N n dst cp)

theorem mem_bank {i : ℕ} : i ∈ bank ↔ i < 30 ∧ i ≠ 26 ∧ i ≠ 27 := by
  simp [bank, not_or]

theorem mem_body {base N n dst cp i : ℕ} :
    i ∈ bodyWrites base N n dst cp ↔
      (i < 30 ∧ i ≠ 26 ∧ i ≠ 27) ∨ (base ≤ i ∧ i < base+N) ∨
      i = base+N+8 ∨ (dst ≤ i ∧ i < dst+N*n) ∨ (cp ≤ i ∧ i < cp+n) := by
  simp only [bodyWrites, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton,
    mem_bank, or_assoc]

/-- Only the spatial information used to verify store destinations. -/
structure Arena where
  base : ℕ
  N : ℕ
  n : ℕ
  dst : ℕ
  cp : ℕ
  low : 30 ≤ base
  room : base+N+9 ≤ dst
  high : dst+N*n ≤ cp

namespace Arena

variable (a : Arena)

abbrev core := bodyWrites a.base a.N a.n a.dst a.cp

/-- The only words needed throughout the loop, including during scoring.
The saved columns and pointers are at descriptor offsets 1, 4 and 6. -/
structure Fixed (u : Memory) : Prop where
  table : u 26 = ↑a.base
  len : u 27 = ↑a.N
  cols : u (a.base+a.N+1) = ↑a.n
  dst : u (a.base+a.N+4) = ↑a.dst
  cp : u (a.base+a.N+6) = ↑a.cp

theorem excludes {d : ℕ} (hit : d ∈ a.core) :
    d ≠ 26 ∧ d ≠ 27 ∧ (d < a.base+a.N ∨ a.base+a.N+8 ≤ d) := by
  have := a.low
  have := a.room
  have := a.high
  rw [mem_body] at hit
  omega

theorem fixed_step {u : Memory} (h : a.Fixed u) {i : Instr} (pc : ℕ)
    (safe : ∀ d, writeTarget u i = some d → d ∈ a.core) :
    a.Fixed (i.exec pc u).2 := by
  have keep (d : ℕ) (outside : d ∉ a.core) : (i.exec pc u).2 d = u d := by
    have ne : writeTarget u i ≠ some d := fun hit => outside (safe _ hit)
    cases i <;> simp only [writeTarget, ne_eq, Option.some.injEq] at ne <;>
      first | rfl | simp only [FasterSVP.RAM.Instr.exec, Finsupp.update_apply, ite_eq_right (Ne.symm ne)]
  refine ⟨(keep _ (fun hit => (a.excludes hit).1 rfl)).trans h.table,
    (keep _ (fun hit => (a.excludes hit).2.1 rfl)).trans h.len, ?_, ?_, ?_⟩
  all_goals
    rw [keep _ (fun hit => by have := (a.excludes hit).2.2; omega)]
    first | exact h.cols | exact h.dst | exact h.cp

end Arena

variable {m n base cp up i : ℕ} {l : Layout} {u : Memory}
    {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c : Fin n → ℤ}
    {us : List (Fin n → ℤ)}

def arena (h : Ready B t c us l base cp up u) : Arena :=
  ⟨base, count us, n, l.coeff, cp, h.low, h.room, h.high⟩

theorem fixed_of_ready (h : Ready B t c us l base cp up u) : (arena h).Fixed u :=
  ⟨h.input.source.header.table, h.input.source.header.length,
    (h.input.descriptor 1 (by decide)).trans h.input.source.header.cols,
    (h.input.descriptor 4 (by decide)).trans h.input.source.header.coeff,
    (h.input.descriptor 6 (by decide)).trans h.input.source.pointAddr⟩

theorem gap_outside (h : Ready B t c us l base cp up u) (lo : 30 ≤ i) (hi : i < base) :
    i ∉ footprint base (count us) n l.coeff cp := by
  have := h.room
  have := h.high
  simp only [footprint, Finset.mem_insert, mem_body]
  omega

theorem footprint_subset (h : Ready B t c us l base cp up u)
    (room : base+count us+9 < l.coeff) :
    footprint base (count us) n l.coeff cp ⊆ Finset.range (cp+n) := by
  have := h.low
  have := h.high
  intro d hd
  simp only [footprint, Finset.mem_insert, mem_body] at hd
  exact Finset.mem_range.mpr (by omega)

end CVPRelease.CorrFrame

#print axioms CVPRelease.CorrFrame.footprint
#print axioms CVPRelease.CorrFrame.Arena.fixed_step
#print axioms CVPRelease.CorrFrame.fixed_of_ready
