import ExactCVP.ReleaseShortestRAMCode

/-! Row-major identity materialization without an initialized buffer. -/

namespace CVPRelease.ShortestRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)
open ScoreRAM

variable {W : Window} {s : LinftySVP.Algorithm.Memory} {a n k t : ℕ}

def indicator (n t : ℕ) : ℤ := 1 / ((t : ℤ) % ((n : ℤ)+1) + 1)

theorem indicator_eq (n t : ℕ) : indicator n t = if t % (n+1) = 0 then 1 else 0 := by
  rw [indicator, ← Int.natCast_succ, ← Int.natCast_emod]
  split
  · next h => simp [h]
  · next h =>
    have pos : 0 < ((t % (n+1) : ℕ) : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero h
    exact Int.ediv_eq_zero_of_lt (by decide) (lt_add_of_pos_left _ pos)

theorem indicator_cell (i j : Fin n) :
    indicator n (i.val*n+j.val) = SVPBoost.unit i j := by
  have diag : (i.val*n+j.val) % (n+1) = 0 ↔ j.val = i.val := by
    constructor
    · intro eq
      have h := Nat.mod_add_mod (i.val*n+j.val) (n+1) i.val
      rw [eq, zero_add, Nat.mod_eq_of_lt (by omega),
        show i.val*n+j.val+i.val = j.val + i.val*(n+1) by ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at h
      exact h.symm
    · intro eq
      rw [eq, ← Nat.mul_succ, Nat.mul_mod_left]
  simp only [indicator_eq, diag, SVPBoost.unit]

theorem indicator_bit (n t : ℕ) : LinftySVP.Algorithm.bits (indicator n t) ≤ 1 := by
  rw [indicator_eq]
  split <;> decide

/-- Invariant about the already written initial interval. -/
structure PrefixRows (a n k : ℕ) (s : LinftySVP.Algorithm.Memory) : Prop where
  base : s 214 = (a : ℤ)
  one : s 120 = 1
  count : s 121 = (k : ℤ)
  index : s 122 = ((n*n-k : ℕ) : ℤ)
  stride : s 123 = (n : ℤ)+1
  total : ∀ t < n*n-k, s (a+t) = indicator n t

theorem PrefixRows.control (inv : PrefixRows a n k s) (high : 258 ≤ a) :
    PrefixRows a n k (s.update ctl 1) := by
  have eq : ctl = 256 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [eq, Finsupp.update_apply, inv.base]
  · simp [eq, Finsupp.update_apply, inv.one]
  · simp [eq, Finsupp.update_apply, inv.count]
  · simp [eq, Finsupp.update_apply, inv.index]
  · simp [eq, Finsupp.update_apply, inv.stride]
  · intro j hj
    simp [eq, Finsupp.update_apply, show a+j ≠ 256 by omega, inv.total j hj]

/-- Only the setup writes 215. -/
theorem setup_exact (high : 258 ≤ a) (cap : a+n*n ≤ W.hi) (total : n+k ≤ W.hi)
    (base : s 214 = (a : ℤ)) (rank : s 211 = (n : ℤ)) (count : s 126 = (k : ℤ)) :
    ∃ y, Traced W (block setupOps) s y 5 (unitsWrites a n) [none,none,none,none,none] ∧
      PrefixRows a n (n*n) y ∧ y 215 = ((n+k : ℕ) : ℤ) := by
  have wn : LinftySVP.Algorithm.addressBits n ≤ (W.env 0).width := address_word (i := n) (by omega)
  have wk : LinftySVP.Algorithm.addressBits k ≤ (W.env 0).width := address_word (i := k) (by omega)
  have one : LinftySVP.Algorithm.bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have zero : LinftySVP.Algorithm.bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W setupOps s := by
    simp [setupOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, rank, count, wn, wk, one, zero]
    omega
  have wr : writesIn (unitsWrites a n) setupOps s := by
    simp [setupOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress, mem_unitsWrites]
  refine ⟨_, ⟨ExactRun.ofBlock setupOps safe wr, rfl, ?_⟩, ?_, ?_⟩
  · apply Observed.ops _ (by simp [setupOps, Named.Op.lower])
    rfl
  · constructor <;> simp [setupOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply,
      base, rank]
  · simp [setupOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply, rank, count]

def unitCellLog (a n t : ℕ) : Log :=
  [none,none,none,none,none,none,some (.write (a+t) (indicator n t))]

def unitArea (a n : ℕ) := (rg 120 6 ∪ {256}) ∪ rg a (n*n)

theorem unit_sub (a n : ℕ) : unitArea a n ⊆ unitsWrites a n := by
  intro i hi
  simp only [unitArea, Finset.mem_union, Finset.mem_singleton, mem_rg] at hi
  rw [mem_unitsWrites]
  omega

def unitsLog (a n : ℕ) : Log :=
  [none,none,none,none,none] ++
    loopLog (fun k : Fin (n*n) => unitCellLog a n k.rev.val) (n*n) le_rfl

theorem units_order (a n : ℕ) :
    stores (unitsLog a n) = List.ofFn (fun t : Fin (n*n) => (a+t.val, indicator n t.val)) := by
  rw [unitsLog, stores_append, loop_stores
    (fun k : Fin (n*n) => (a+k.rev.val, indicator n k.rev.val)) (fun _ => rfl)]
  change List.ofFn _ = _
  apply congrArg List.ofFn
  funext i
  rw [show (i.rev.castLE (le_refl (n*n))).rev = i from Fin.rev_rev i]

#print axioms indicator_cell
#print axioms setup_exact
#print axioms units_order

end CVPRelease.ShortestRAM
