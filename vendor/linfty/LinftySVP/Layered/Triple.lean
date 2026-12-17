module

public import LinftySVP.Layered.Prefix

@[expose] public section


/-! Framed functional postconditions hold at all placements. Time and operand
prefixes apply at placements below the caller's code limit. -/

noncomputable section
namespace LinftySVP.Layered
open Algorithm Structured Constructors Resources ResourceRulesReturning

variable {ctl r L : ℕ} {a b : Stmt} {p q : Memory → Prop} {e : Envelope}
variable {ca : Returning ctl a p} {cb : Returning ctl b q}

theorem slice_value {d : Finset ℕ} {m : ℕ → ℤ} {a : ℕ} {v : ℤ}
    (h : Heap.slice d m a = some v) : m a = v := by
  by_cases ha : a ∈ d <;> simp_all [Heap.slice]

theorem holds_read {P : HProp} {m : Memory} {a : ℕ} {v : ℤ}
    (h : holds P m) (owns : ∀ l, P l → l a = some v) : m a = v :=
  slice_value (owns _ h.choose_spec)

structure BranchPrice (P : HProp) (ctl r L A W : ℕ) (e : Envelope) : Prop where
  distinct : ctl ≠ r
  addresses : ∀ h, P h → max L (max ctl r) < 2^A
  one : 1 ≤ W
  test : ∀ h, P h → ∃ v, h r = some v ∧ bits v ≤ W
  cells : ∀ h, P h → max ctl r < e.cells
  literal : 1 ≤ e.width

theorem BranchPrice.transfer_time {P : HProp} {A W : ℕ} (h : BranchPrice P ctl r L A W e)
    {m : Memory} (hs : holds P m) (s : State) {target : ℕ} (ht : target ≤ L) :
    (transfer ctl target s).time ≤ s.time + 2*price A W := by
  have addr := h.addresses _ hs.choose_spec
  have one : bits (1 : ℤ) ≤ W := h.one
  have first := cost_le_price (m := s.mem) (i := .const ctl 1) (A := A) (W := W) (by
    simp [FitsPrice,pricedAddresses,memoryAddresses,operands,one]; omega)
  have second := cost_le_price (m := s.mem.update ctl 1) (i := .jmpPos ctl target) (A := A) (W := W)
    (by simp [FitsPrice,pricedAddresses,operands,one]; omega)
  change s.time + instructionCost s.mem (.const ctl 1) +
    instructionCost (s.mem.update ctl 1) (.jmpPos ctl target) ≤ _
  omega

namespace Refines
end Refines

section Arrays
end Arrays

/-- A list of named primitive instructions executes from left to right. -/
def block {V : Type} : List (Named.Op V) → Named.Stmt V
  | [] => .skip
  | op :: ops => .seq (.atom op) (block ops)

namespace LoopBlock
end LoopBlock
end LinftySVP.Layered
