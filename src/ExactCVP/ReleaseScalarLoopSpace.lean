import ExactCVP.ReleaseScalarLoopTrace

/-!
# Peak space under arbitrary placement and arbitrary initial scratch

The load instruction only constrains the width of its pointer in
`InstructionBounds`. To bound its result we use the certified next
instruction, whose first operand is the freshly loaded value.
-/

namespace CVPRelease.ScalarLoop

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI
open ScalarBounds (ratBits attempts)
open LinftySVP.WordRAM.Compiler
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open GaussRAM (direct PriceTrace)

variable {P : Program} {s z : State} {n cells d : ℕ}
  {states : ℕ → State} {ops : ℕ → Instr}

private theorem direct_bits {m : Memory} {i : Instr} (ok : direct i = true)
    (bound : InstructionBounds cells d m i) (pc a : ℕ) :
    (i.exec pc m).2 a = m a ∨ bits ((i.exec pc m).2 a) ≤ 2*d+1 := by
  have upd (r : ℕ) (v : ℤ) (hv : bits v ≤ 2*d+1) :
      (m.update r v) a = m a ∨ bits ((m.update r v) a) ≤ 2*d+1 := by
    by_cases e : a = r
    · right
      simpa [e] using hv
    · left
      simp [Finsupp.update_apply, e]
  cases i with
  | const r v => exact upd r v (bound.2.trans (by omega))
  | add r l b => exact upd r _ ((bits_add_bound _ _ bound.2.2.2.1 bound.2.2.2.2).trans (by omega))
  | sub r l b => exact upd r _ ((bits_sub_bound _ _ bound.2.2.2.1 bound.2.2.2.2).trans (by omega))
  | mul r l b =>
    exact upd r _ ((AtanLoop.product_bits bound.2.2.2.1 bound.2.2.2.2).trans (by omega))
  | ediv r l b =>
    have div : bits (m l / m b) ≤ bits (m l) := Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)
    exact upd r _ ((div.trans bound.2.2.2.1).trans (by omega))
  | jmpPos => exact Or.inl rfl
  | _ => cases ok

theorem changed_bits (t : PriceTrace P s z n states ops)
    (data : LocalPrefix P s.pc s n cells d) (exitPc : z.pc = s.pc+272)
    (j : ℕ) (hj : j ≤ n) (a : ℕ) :
    (states j).mem a = s.mem a ∨ bits ((states j).mem a) ≤ 2*d+1 := by
  induction j with
  | zero => rw [t.start]; exact Or.inl rfl
  | succ j ih =>
    obtain ⟨_, _, _, i, fetch, ok, bound⟩ := data j hj (states j) (t.support (by omega))
    have step := t.next j hj
    rw [← Option.some.inj (fetch.symm.trans (t.fetch j hj))] at step
    rcases ok with straight | ⟨rfl, inside, read⟩
    · rw [step]
      change (i.exec (states j).pc (states j).mem).2 a = _ ∨
        bits ((i.exec (states j).pc (states j).mem).2 a) ≤ _
      rcases direct_bits straight bound (states j).pc a with same | small
      · rw [same]
        exact ih (by omega)
      · exact Or.inr small
    · have pc : (states (j+1)).pc = (states j).pc+1 := by rw [step]; rfl
      have later : j+1 < n := by
        refine lt_of_le_of_ne hj fun eq => ?_
        rw [eq, t.finish, exitPc] at pc
        omega
      by_cases h : a = 24
      · subst a
        have live := (data _ later _ (t.support hj)).1
        rw [← pc] at read
        have decode := data.bounds _ later _ (t.support hj) live _ read
        exact Or.inr (decode.2.2.2.1.trans (by omega))
      · rw [step]
        change ((states j).mem.update 24 _) a = _ ∨ bits (((states j).mem.update 24 _) a) ≤ _
        simpa [Finsupp.update_apply, h] using ih (by omega)

theorem peak_bound (t : PriceTrace P s z n states ops)
    (data : LocalPrefix P s.pc s n cells d) (exitPc : z.pc = s.pc+272)
    (wr : WritePrefix P s n writes) :
    z.peak ≤ max s.peak (space s.mem + 38*(2*d+11)) := by
  have size (j : ℕ) (hj : j ≤ n) : space (states j).mem ≤ space s.mem + 38*(2*d+11) := by
    rw [← writes_card]
    apply ExpLoop.space_changes (d := 2*d+1)
    intro a
    by_cases hit : a ∈ writes
    · rcases changed_bits t data exitPc j hj a with same | small
      · exact Or.inl same
      · refine Or.inr ⟨hit, ?_, small⟩
        rw [mem_writes] at hit
        exact Nat.size_le_size (show a ≤ 256 by omega)
    · exact Or.inl (wr.frame j hj _ (t.support hj) a hit)
  suffices ∀ j ≤ n, (states j).peak ≤ max s.peak (space s.mem + 38*(2*d+11)) by
    rw [← t.finish]
    exact this n le_rfl
  intro j hj
  induction j with
  | zero => rw [t.start]; exact le_max_left ..
  | succ j ih =>
    have current := size (j+1) hj
    rw [t.next j hj] at current ⊢
    exact max_le (ih (by omega)) (current.trans (le_max_right ..))

end CVPRelease.ScalarLoop
