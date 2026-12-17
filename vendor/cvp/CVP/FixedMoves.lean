module

public import CVPBase.Selection
public import CVPBase.Arithmetic.Width

/-!
# One correction step with a fixed move table

For the residual `B c - t`, subtracting twice the lattice vector `B u`
amounts to replacing the coefficient vector by `c - 2u`. The move list
below is the tail of the table. Position zero is always the zero move.

Only the scan runs on the RAM. Forming the keys and looking up a move
using the returned index are mathematical operations in this client.
-/

@[expose] public section

namespace CVP.FixedMoves

open CVPBase.Distance CVPBase.Selection LinftySVP.Algorithm

variable {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
  (c : Fin n → ℤ) (us : List (Fin n → ℤ))

def move (u : Fin n → ℤ) : Fin n → ℤ := fun j => c j - 2 * u j

@[simp] theorem move_zero : move c 0 = c := by
  funext j
  simp [move]

/-- Keep all occurrences, including repeated moves and any extra zeros. -/
def rows := (0 :: us).map (move c)

def keys := (rows c us).map (key B t)

/-- The index and the move it names. Ties are settled by list position. -/
structure Choice (i : ℕ) (u : Fin n → ℤ) : Prop where
  found : (0 :: us)[i]? = some u
  best : ∀ j v, (0 :: us)[j]? = some v →
    squared B t (move c u) ≤ squared B t (move c v) ∧
      (squared B t (move c u) = squared B t (move c v) → i ≤ j)
  stop : i = 0 ↔ ∀ v ∈ 0 :: us, squared B t c ≤ squared B t (move c v)
  unchanged : move c u = c ↔ i = 0
  descent : i ≠ 0 → squared B t (move c u) < squared B t c

theorem choice_of_first {i : ℕ}
    (first : FirstAt (fun u => squared B t (move c u)) (0 :: us) i) :
    ∃ u, Choice B t c us i u := by
  have stop := first.keeps_head
  obtain ⟨u, found, best⟩ := first
  have head := best 0 0 rfl
  simp only [move_zero] at head stop
  have strict (ne : i ≠ 0) : squared B t (move c u) < squared B t c :=
    lt_of_le_of_ne head.1 fun eq => ne (Nat.eq_zero_of_le_zero (head.2 eq))
  refine ⟨u, found, best, ?_, ?_, strict⟩
  · simpa only [List.forall_mem_cons, move_zero, le_refl, true_and] using stop
  · constructor
    · intro eq
      by_contra h
      exact (strict h).ne (congrArg (squared B t) eq)
    · rintro rfl
      have eq : (0 : Fin n → ℤ) = u := Option.some.inj found
      rw [← eq, move_zero]

/-- One execution from a placed score table. The actual cells 10 and 11
hold the winning key and the exact nonnegative index. No decoding by
truncating a potentially negative register is needed. -/
theorem run_step (base : ℕ) (hb : 12 ≤ base) :
    let ks := keys B t c us
    let w := maxBits ks
    let mem := Program.pack base ks
    ∃ s i u, run Program.host (Program.fuel us.length) (init mem) = PMF.pure s ∧
      s.halted = true ∧ s.mem 11 = (i : ℕ) ∧ s.mem 10 = key B t (move c u) ∧
      Choice B t c us i u ∧
      (∀ a, 12 ≤ a → s.mem a = mem a) ∧
      s.time ≤ Program.costBound base us.length w ∧
      s.peak ≤ (us.length + 3) * (2 * Program.widthBound 3 base us.length w + 1) +
        2 * s.time := by
  intro ks w mem
  let k := fun u => key B t (move c u)
  let r := firstMin (k 0) (us.map k)
  have hks : ks = k 0 :: us.map k := by
    simp only [ks, keys, rows, List.map_map, List.map_cons, k, Function.comp_def]
  have width : ∀ x ∈ k 0 :: us.map k, bits x ≤ w := by
    rw [← hks]
    exact fun _ hx => bits_le_maxBits hx
  have table := Program.table_pack base hb (k 0) (us.map k)
  obtain ⟨s, law, halt, value, idx, frame, time, peak⟩ := Program.host_correct table width
  have footprint := Program.space_pack base hb (k 0) (us.map k) width
  rw [List.length_map] at law time footprint
  have first := firstAt_by_key k (fun u => squared B t (move c u))
    (fun u v => key_le_iff B t (move c u) (move c v)) 0 us
  obtain ⟨u, pick⟩ := choice_of_first B t c us first
  have winner : (k 0 :: us.map k)[r.1]? = some (k u) := by
    rw [← List.map_cons, List.getElem?_map, show (0 :: us)[r.1]? = some u from pick.found]
    rfl
  have eq : r.2 = k u :=
    Option.some.inj ((firstMin_spec (k 0) (us.map k)).1.symm.trans winner)
  unfold mem
  rw [hks]
  exact ⟨s, r.1, u, law, halt, idx, value.trans eq, pick, frame, time,
    peak.trans (Nat.add_le_add_right footprint _)⟩

end CVP.FixedMoves
