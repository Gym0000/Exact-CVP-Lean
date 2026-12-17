import ExactCVP.ReleaseWalkAdvanceRuns

/-!
# Placement-independent cost of the fixed text

Only direct arithmetic and constants are executed. This permits the same
width bound and price at every entry address, even when the surrounding
program is much larger than the data window.
-/

namespace CVPRelease.WalkAdvance

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LinkedBounds
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open Guest

/-- The same raw instruction list can be embedded at every location. -/
def code : Program := fragment ctl (lowered text) 0

theorem block_fixed (os : Ops) (p q : ℕ) :
    fragment ctl (lowered (block os)) p = fragment ctl (lowered (block os)) q := by
  induction os generalizing p q with
  | nil => rfl
  | cons o os ih =>
    simp only [block, Named.Stmt.lower, fragment_seq]
    rw [ih _ (q + (Stmt.atom (o.lower bank 0)).size)]
    rfl

theorem fragment_eq (pc : ℕ) : fragment ctl (lowered text) pc = code :=
  block_fixed ops pc 0

theorem code_length : code.length = ticks := by rw [code, fragment_length, text_size]

theorem placed_code (before after : Program) :
    Placed (before ++ code ++ after) before.length code := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

variable {w : Window} {os : Ops} {m : Memory} {H : Program} {z : State} {h P : ℕ}

/-- The sign and size of each priced word are taken at its actual read. -/
theorem charge_bound (safe : safeBlock w os m) :
    Clear.blockCharge os m ≤ w.unit 0 * os.length := by
  induction os generalizing m with
  | nil => simp [Clear.blockCharge]
  | cons op os ih =>
    have pay := cost_le_price (op_bounds safe.2.1 0).2
    rw [Clear.blockCharge, List.length_cons, Nat.mul_succ, Nat.add_comm (_ * _)]
    exact Nat.add_le_add pay (ih safe.2.2)

/-- The absolute return address need not fit the operand window. -/
theorem block_prefix (safe : safeBlock w os z.mem) (live : z.halted = false)
    (pl : At H z.pc (fragment ctl (lowered (block os)) z.pc)) :
    PrefixBounds H z os.length w.hi (w.env 0).width := by
  induction os generalizing z with
  | nil => intro k hk; exact False.elim (Nat.not_lt_zero k hk)
  | cons op os ih =>
    let c := Deterministic.atom ctl (op.lower bank 0) safe.1
    have first : run H 1 z = PMF.pure (c.result z) := c.correct H z live pl.first
    have fetch : H[z.pc]? = some (op.lower bank 0).instruction := by
      simpa [fragment, locations, Event.instruction, Named.Stmt.lower] using
        pl.first 0 (by simp [fragment, locations, Named.Stmt.lower])
    have head := Constructors.ResourceRulesReturning.one H z _ _ _ fetch (op_bounds safe.2.1 0).1
    rw [List.length_cons, Nat.add_comm]
    apply head.append first
    intro u hu
    obtain rfl : u = c.result z := (PMF.mem_support_pure_iff ..).mp hu
    exact ih safe.2.2 (c.result_running z live) pl.second

/-- The exact charge is a sum over the 57 successive memories. -/
noncomputable def bill (m : Memory) : ℕ := Clear.blockCharge ops m

def budget (h P : ℕ) : Adaptive.Charge :=
  ⟨ticks, ticks * (28 + Nat.pow (WalkState.width h P + 12) 2)⟩

theorem unit_eq (h P : ℕ) :
    (window h P).unit 0 = 28 + (WalkState.width h P + 12)^2 := by
  rw [Window.unit, window_hi, operand_width, price,
    show addressBits (max 258 0) = 9 by decide]

theorem bill_le (safe : safeBlock (window h P) ops m) :
    bill m ≤ (budget h P).time := by
  have a := charge_bound safe
  rw [unit_eq, length_ops, Nat.mul_comm] at a
  exact a

#print axioms code
#print axioms budget
#print axioms fragment_eq
#print axioms charge_bound
#print axioms block_prefix
#print axioms bill_le

end CVPRelease.WalkAdvance
