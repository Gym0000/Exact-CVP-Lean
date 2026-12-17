import ExactCVP.ReleaseAdjCheckLoop

/-! # Word lengths and the caller's instruction prices -/

namespace CVPRelease.AdjCheck

open LinftySVP.Algorithm (bits addressBits Memory State Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open CacheRAM (Materialized diagonals predecessors targets cells)

variable {n a w : ℕ} {s : Memory} {C : Cache n}

open ScalarBounds (size_add size_mul)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm (WellFormed)

/-- A proof parameter obtained from the two arrays. It is never passed
to the RAM. The maximum over the empty stream is zero. -/
def cacheBits (C : Cache n) :=
  (List.ofFn fun i => max (bits (diag C i)) (bits (C.before i))).foldr max 0

theorem cacheBits_le : cacheBits C ≤ w ↔ Fits w C := by
  have fold (xs : List ℕ) : xs.foldr max 0 ≤ w ↔ ∀ x ∈ xs, x ≤ w := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [max_le_iff, ih]
  rw [cacheBits, fold]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    max_le_iff]
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.diagonal i,h.before i⟩⟩

theorem cache_fits (C : Cache n) : Fits (cacheBits C) C := cacheBits_le.mp le_rfl

theorem cacheBits_region (h : Materialized a C s) (reg : Edge.RegionFits s a (cells n) w) :
    cacheBits C ≤ w := by
  apply cacheBits_le.mpr
  constructor
  · intro i
    rw [diag, ← h.diag, diagonals, targets, Nat.add_assoc, Nat.add_assoc]
    apply reg
    unfold cells
    omega
  · intro i
    rw [← h.prev, predecessors, diagonals, targets, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
    apply reg
    unfold cells
    omega

/-- The counted address range includes the cache and its last denominator.
The latter is preserved and need not be small. -/
def window (a n w : ℕ) : Window := ⟨258, a+cells n, 2*w+2, by decide⟩

theorem layout (high : 257 ≤ a) (n w : ℕ) : Layout (window a n w) a n w :=
  ⟨high, le_rfl, by simp only [window, Window.env]; omega⟩

def addressBudget (a n pc : ℕ) := a.size + 2*n.size + pc.size + 6

theorem address_bound (a n pc : ℕ) :
    addressBits (max (a+cells n) (pc+30)) ≤ addressBudget a n pc := by
  have sq := size_mul (le_refl n.size) (le_refl n.size)
  have lin := size_mul (by decide : Nat.size 3 ≤ 2) (le_refl n.size)
  have sum : (n*n+3*n).size ≤ 2*n.size+2+1 :=
    size_add (sq.trans (by omega)) (lin.trans (by omega))
  have len : (cells n).size ≤ 2*n.size+2+1+1 :=
    size_add sum ((by decide : Nat.size 1 ≤ 1).trans (by omega))
  change (max (a+cells n) (pc+30)).size ≤ a.size + 2*n.size + pc.size + 5 + 1
  rcases le_total (a+cells n) (pc+30) with h|h
  · rw [max_eq_right h]
    exact size_add (by omega) ((by decide : Nat.size 30 ≤ 5).trans (by omega))
  · rw [max_eq_left h]
    exact size_add (by omega) (len.trans (by omega))

def operandBudget (a n w pc : ℕ) := 2*w + addressBudget a n pc + 4

def fee (a n w pc : ℕ) :=
  (1 + 3*addressBudget a n pc + (operandBudget a n w pc + 1)^2) * (17*n+12)

theorem budgets (a n w pc : ℕ) :
    let W := window a n w
    (W.env (pc+30)).width ≤ operandBudget a n w pc ∧
      W.unit (pc+30) * ticks n ≤ fee a n w pc := by
  intro W
  have addr : addressBits (max W.hi (pc+30)) ≤ addressBudget a n pc := address_bound ..
  have width : (W.env (pc+30)).width ≤ operandBudget a n w pc := by
    have : W.width = 2*w+2 := rfl
    simp only [Window.env, operandBudget]
    omega
  refine ⟨width, ?_⟩
  rw [fee, ← rate]
  apply Nat.mul_le_mul_right
  change 1 + 3*addressBits (max W.hi (pc+30)) + ((W.env (pc+30)).width+1)^2 ≤ _
  exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (Nat.add_le_add_right width _) _)

variable {P : Program} {z v : State} {post : Memory → Prop}

/-- The polynomial estimate holds for the very same return state as the
deterministic execution and the memory frame. Only the auxiliary peak
estimate needs the usual initial well-formedness condition. -/
theorem polynomial (done : CacheRAM.Charged (window a n w) P z v text 30 (ticks n) writes post) :
    PrefixBounds P z (ticks n) (a+cells n) (operandBudget a n w z.pc) ∧
    v.time ≤ z.time + fee a n w z.pc ∧
    (WellFormed z → v.peak ≤ z.peak + 2 * fee a n w z.pc) := by
  obtain ⟨width,price⟩ := budgets a n w z.pc
  exact ⟨done.bounds.mono le_rfl width, done.cost.trans (Nat.add_le_add_left price _),
    fun wf => (done.peak wf).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 price) _)⟩

#print axioms cacheBits
#print axioms cacheBits_le
#print axioms cacheBits_region
#print axioms window
#print axioms addressBudget
#print axioms operandBudget
#print axioms fee
#print axioms budgets
#print axioms polynomial
end CVPRelease.AdjCheck
