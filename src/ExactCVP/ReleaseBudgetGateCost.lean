import ExactCVP.ReleaseBudgetGateSecond

/-!
# Placed executions and bit cost

Restrict the address window to the bank on rejection. The physical prefix
bound then excludes even an indirect access to the count word. Widening the
window leaves the execution, the number of instructions, and the frame intact.
-/

namespace CVPRelease.BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

/-- A polynomial in rank, unsigned data width, address width and PC width.
The step bound is linear in the rank for either gate and their composition. -/
def timeBound (n B A P : ℕ) : ℕ :=
  (1 + 3*(A+P) + (n+B+10+(A+P)+3)^2) * (10*n+36)

/-- The high endpoint is exclusive. -/
def localWindow (n B hi : ℕ) : Window := ⟨258, hi, n+B+10, by decide⟩

variable {w v : Window} {code : Text} {m u : Memory} {k n B hi L : ℕ}
    {P : Program} {s z : State} {E : Finset ℕ} {post : Memory → Prop}

private theorem unit_mono (a : v.hi ≤ w.hi) (b : v.width ≤ w.width) :
    v.unit L ≤ w.unit L ∧ (v.env L).width ≤ (w.env L).width := by
  have addr : addressBits (max v.hi L) ≤ addressBits (max w.hi L) :=
    Nat.size_le_size (max_le_max a (le_refl L))
  have wide : (v.env L).width ≤ (w.env L).width := by
    simp only [Window.env]
    omega
  exact ⟨Nat.add_le_add (by omega) (Nat.pow_le_pow_left (Nat.add_le_add_right wide 1) 2), wide⟩

theorem widenSpan (a : v.hi ≤ w.hi) (b : v.width ≤ w.width) (h : Span v L P s z k) :
    Span w L P s z k := by
  obtain ⟨priceLe, widthLe⟩ := unit_mono (L := L) a b
  exact ⟨h.run, h.prefix.mono a widthLe,
    h.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ priceLe) _)⟩

theorem widenSteps (a : v.hi ≤ w.hi) (b : v.width ≤ w.width) (h : Steps v code m u k) :
    Steps w code m u k := by
  intro start hm
  obtain ⟨stop, mem, pc, live, placed⟩ := h start hm
  exact ⟨stop, mem, pc, live, fun prog running atCode top fits =>
    widenSpan a b (placed prog running atCode top fits)⟩

theorem widenRuns (a : v.hi ≤ w.hi) (b : v.width ≤ w.width)
    (h : Runs v code m k E post) : Runs w code m k E post := by
  obtain ⟨out, j, path, le, val, fr, pre⟩ := h
  exact ⟨out, j, widenSteps a b path, le, val, fr, pre⟩

private theorem address_max (x y : ℕ) :
    addressBits (max x y) ≤ addressBits x + addressBits y := by
  rcases le_total x y with le | le
  · rw [max_eq_right le]
    omega
  · rw [max_eq_left le]
    omega

theorem span_time (h : Span (localWindow n B hi) L P s z k) (le : k ≤ 10*n+36) :
    z.time ≤ s.time + timeBound n B (addressBits hi) (addressBits L) := by
  apply h.time.trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul _ le
  have addr := address_max hi L
  simp only [Window.unit, Window.env, price, localWindow]
  exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) 2)

/-- All addresses, including effective addresses of indirect instructions. -/
def AccessBelow (P : Program) (s : State) (k hi : ℕ) : Prop :=
  AtSteps P k s (fun mem op => ∀ a ∈ memoryAddresses mem op, a < hi)

theorem span_access (h : Span w L P s z k) : AccessBelow P s k w.hi := by
  intro j hj x hx live op fetch
  have bound := h.prefix j hj x hx live op fetch
  cases op <;> simp [memoryAddresses, LinftySVP.WordRAM.Compiler.InstructionBounds] at bound ⊢
  all_goals omega

theorem AccessBelow.excludes {a : ℕ} (access : AccessBelow P s k hi) (high : hi ≤ a) :
    AtSteps P k s (fun mem op => a ∉ memoryAddresses mem op) := by
  intro j hj x hx live op fetch used
  exact Nat.not_lt.mpr high (access j hj x hx live op fetch a used)

/-- A single witness for all guarantees. The path is usable at every placement,
and the reported physical run, time, write prefix, address bound and return
state specialize that path at the caller's actual entry. -/
def Execution (w : Window) (code : Text) (P : Program) (s : State)
    (n B hi fuel : ℕ) (E : Finset ℕ) (post : Memory → Prop) : Prop :=
  ∃ (k : ℕ) (z : State), Steps w code s.mem z.mem k ∧ k ≤ fuel ∧ post z.mem ∧ SameOutside E s.mem z.mem ∧
    PrefixIn code s.mem k E ∧ z.pc = s.pc + (lowered code).size ∧ z.halted = false ∧
    Span w z.pc P s z k ∧ WritePrefix P s k E ∧ AccessBelow P s k hi ∧
    z.time ≤ s.time + timeBound n B (addressBits hi) (addressBits z.pc)

theorem Execution.runs (h : Execution w code P s n B hi k E post) :
    Runs w code s.mem k E post := by
  obtain ⟨j, y, path, le, val, fr, pre, _⟩ := h
  exact ⟨y.mem, j, path, le, val, fr, pre⟩

theorem execute (r : Room w n B) (cells : hi ≤ w.hi) (cost : k ≤ 10*n+36)
    (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered code) s.pc))
    (h : Runs (localWindow n B hi) code s.mem k E post) :
    Execution w code P s n B hi k E post := by
  obtain ⟨out, j, path, le, val, fr, pre⟩ := h
  obtain ⟨y, mem, pc, running, span⟩ := path s rfl
  have runAt := span P live placed y.pc pc.ge
  subst out
  exact ⟨j, y, widenSteps cells r.width path, le, val, fr, pre, pc, running live,
    widenSpan cells r.width runAt, pre P s rfl live placed, span_access runAt,
    span_time runAt (le.trans cost)⟩

end CVPRelease.BudgetGate
