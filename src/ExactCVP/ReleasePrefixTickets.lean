import ExactCVP.ReleasePrefixSum

/-!
Read-only consequences of the completed table for arbitrarily many zero-based tickets.
These are specifications on a single returned memory and introduce no additional RAM pass.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main
open RSA.RAM.Lib RSA.RAM.Lib.Compose

namespace CVPRelease.Prefix

variable {m u : Memory} {p q i j t : ℕ} {ws : List ℕ}

theorem mass_mono (ws : List ℕ) : Monotone (mass ws) := by
  apply monotone_nat_of_le_succ
  intro a
  by_cases h : a < ws.length
  · rw [mass_succ h]
    exact Nat.le_add_right ..
  · have h₁ : ws.length ≤ a := by omega
    have h₂ : ws.length ≤ a+1 := by omega
    simp only [mass, List.take_of_length_le h₁, List.take_of_length_le h₂, le_refl]

/-- A ticket belongs to the first physical cell whose inclusive total exceeds it. -/
def TicketCell (u : Memory) (q n t i : ℕ) : Prop :=
  i < n ∧ (∀ j < i, u (q+j) ≤ (t : ℤ)) ∧ (t : ℤ) < u (q+i)

namespace PrefixResult

theorem monotone (r : PrefixResult m p q ws u) (hij : i ≤ j) (hj : j < ws.length) :
    u (q+i) ≤ u (q+j) := by
  rw [r.cell (hij.trans_lt hj), r.cell hj]
  exact Int.ofNat_le.mpr (mass_mono ws (Nat.succ_le_succ hij))

theorem last (r : PrefixResult m p q ws u) (ne : ws ≠ []) :
    u (q+(ws.length-1)) = u 25 := by
  have h := List.length_pos_iff.mpr ne
  rw [r.cell (by omega), Nat.sub_add_cancel h, List.take_length, r.total]

/-- The half-open ticket interval has exactly the chosen weight as its length.
Consecutive equal totals therefore contribute no tickets. -/
theorem ticket_iff (r : PrefixResult m p q ws u) (hi : i < ws.length) :
    TicketCell u q ws.length t i ↔ mass ws i ≤ t ∧ t < mass ws i + ws[i] := by
  rw [← mass_succ hi]
  have upper : u (q+i) = (mass ws (i+1) : ℤ) := r.cell hi
  constructor
  · rintro ⟨_, prev, top⟩
    rw [upper] at top
    refine ⟨?_, by exact_mod_cast top⟩
    cases i with
    | zero => simp
    | succ k =>
      have lower := prev k (Nat.lt_succ_self k)
      have cell : u (q+k) = (mass ws (k+1) : ℤ) := r.cell (by omega)
      rw [cell] at lower
      exact_mod_cast lower
  · rintro ⟨low, top⟩
    refine ⟨hi, ?_, by rw [upper]; exact_mod_cast top⟩
    intro a ha
    rw [r.cell (ha.trans hi)]
    exact Int.ofNat_le.mpr ((mass_mono ws ha).trans low)

/-- This single returned memory works simultaneously for every valid ticket.
When the total vanishes the domain of tickets is empty. -/
theorem tickets (r : PrefixResult m p q ws u) (ht : t < ws.sum) :
    ∃! i, TicketCell u q ws.length t i := by
  have pos : ws ≠ [] := by
    intro eq
    simp [eq] at ht
  have hn := List.length_pos_iff.mpr pos
  have reaches : ∃ a, t < mass ws (a+1) := by
    refine ⟨ws.length-1, ?_⟩
    rwa [Nat.sub_add_cancel hn, mass_length]
  let a := Nat.find reaches
  have top : t < mass ws (a+1) := Nat.find_spec reaches
  have ha : a < ws.length := by
    have le : a ≤ ws.length-1 :=
      Nat.find_min' reaches (by rwa [Nat.sub_add_cancel hn, mass_length])
    omega
  have prev : ∀ j < a, u (q+j) ≤ (t : ℤ) := by
    intro k hk
    rw [r.cell (hk.trans ha)]
    exact Int.ofNat_le.mpr (le_of_not_gt (Nat.find_min reaches hk))
  have pick : TicketCell u q ws.length t a :=
    ⟨ha, prev, by rw [r.cell ha]; exact Int.ofNat_lt.mpr top⟩
  refine ⟨a, pick, ?_⟩
  intro k hk
  rcases lt_trichotomy k a with h | h | h
  · exact False.elim ((not_lt_of_ge (prev _ h)) hk.2.2)
  · exact h
  · exact False.elim ((not_lt_of_ge (hk.2.1 _ h)) pick.2.2)

theorem positive_weight (r : PrefixResult m p q ws u) (h : TicketCell u q ws.length t i) :
    0 < ws[i]'h.1 := by
  have := (r.ticket_iff h.1).mp h
  omega

end PrefixResult

end CVPRelease.Prefix
