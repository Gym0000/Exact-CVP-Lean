module

public import LinftySVP.Algorithm.Structured

@[expose] public section


/-!
# Returning contracts and probabilistic calls

`Returning` records a stopping distribution of `(number of instructions, state)`.
Its continuation equation holds in arbitrary caller text and memory, and for
every larger fuel. Consequently branches with different running times compose
without executing the caller prematurely. `pre` is a memory assertion; program
placement, control addresses and the final halt are supplied by this module.
-/

noncomputable section

namespace LinftySVP.Algorithm.Structured

/-- Equality of continuations is needed only on outcomes with positive mass. -/
theorem bind_congr_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · have hz : p a = 0 := by simpa only [PMF.mem_support_iff, not_not] using ha
    simp [hz]

/-- A composable, possibly random, returning fragment. Bounds are metadata;
every effect still comes from the fixed closed `Stmt` instruction text. -/
structure Returning (control : ℕ) (code : Stmt) (pre : Memory → Prop) where
  law : State → PMF (ℕ × State)
  bound : State → ℕ
  within : ∀ s, pre s.mem → ∀ z ∈ (law s).support, z.1 ≤ bound s
  return_pc : ∀ s, pre s.mem → ∀ z ∈ (law s).support, z.2.pc = s.pc + code.size
  running : ∀ s, pre s.mem → s.halted = false →
    ∀ z ∈ (law s).support, z.2.halted = false
  correct : ∀ P s fuel, pre s.mem → s.halted = false →
    At P s.pc (fragment control code s.pc) → bound s ≤ fuel →
    run P fuel s = (law s).bind (fun z => run P (fuel - z.1) z.2)

namespace Returning

/-- Central layout lemma for both deterministic and random branch calls. -/
theorem if_parts {P : Program} {control condition entry : ℕ} {yes no : Stmt}
    (hcode : At P entry (fragment control (.ifPos condition yes no) entry)) :
    P[entry]? = some (.jmpPos condition (entry + no.size + 3)) ∧
    At P (entry + 1) (fragment control no (entry + 1)) ∧
    At P (entry + 1 + no.size)
      [.const control 1, .jmpPos control (entry + no.size + 3 + yes.size)] ∧
    At P (entry + no.size + 3) (fragment control yes (entry + no.size + 3)) := by
  have hp : At P entry
      (([.jmpPos condition (entry + no.size + 3)] ++ fragment control no (entry + 1)) ++
        ([.const control 1, .jmpPos control (entry + no.size + 3 + yes.size)] ++
          fragment control yes (entry + no.size + 3))) := by
    simpa only [fragment_ifPos, List.append_assoc] using hcode
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hp.left.left 0 (by simp)
  · simpa using hp.left.right
  · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp.right.left
  · have hh := hp.right.right
    have he : entry + (([.jmpPos condition (entry + no.size + 3)] : Program) ++
        fragment control no (entry + 1)).length +
          ([.const control 1, .jmpPos control (entry + no.size + 3 + yes.size)] :
            Program).length = entry + no.size + 3 := by simp; omega
    simpa only [he] using hh

end Returning

end LinftySVP.Algorithm.Structured
