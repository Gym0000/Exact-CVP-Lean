import ExactCVP.ReleaseTileCountPlaced

/-! # Observable guarantees at every prefix of the counter -/

namespace CVPRelease.TileCount

open CVP.BlockSearch BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {w : Window} {m : Memory} {b base p j : ℕ} {d : Request} {xs : Rows}
    {P : Program} {s : State}

/-- At every intermediate clock, the entire caller bank 200 through 212
and every input word except the designated output retain their values.
The final clause covers unrelated heap data as well. -/
def Preserved (s : State) (P : Program) (j p base g : ℕ) : Prop :=
  ∀ i ≤ j, ∀ u ∈ (run P i s).support,
    (∀ a, 200 ≤ a → a ≤ 212 → u.mem a = s.mem a) ∧
    (∀ a, base ≤ a → a < base + 2*g → a ≠ p → u.mem a = s.mem a) ∧
    (∀ a, 256 < a → a ≠ p → u.mem a = s.mem a)

theorem prefix_preserved (stream : Stream w b m p base xs)
    (pre : WritePrefix P s j (footprint p)) : Preserved s P j p base xs.length := by
  intro i le u hu
  have fr := pre.frame i le u hu
  refine ⟨fun a lo hi => fr a (bank_protected stream.high lo hi), ?_, ?_⟩
  · intro a lo hi ne
    apply fr
    rw [footprint, Finset.mem_union, Finset.mem_singleton]
    exact fun h => Finset.disjoint_left.mp stream.free (scratch_sub (h.resolve_right ne))
      (mem_rg.mpr ⟨lo, hi⟩)
  · intro a high ne
    apply fr
    rw [mem_footprint]
    omega

/-- A concrete caller may enter anywhere, with any time, space and
scratch. The run, frame, input preservation, exact output and polynomial
time bound all refer to the same return clock. -/
theorem counter_placed (r : Room w d.n (countBits b)) (hv : d.v < 2^b)
    (i : d.Ready s.mem) (stream : Stream w b s.mem p base xs) (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered counter) s.pc)) :
    ∃ (j : ℕ) (z : State), Steps w counter s.mem z.mem j ∧
      j ≤ 6*(d.n/10) + 15*xs.length + 17 ∧ z.pc = s.pc + 36 ∧ z.halted = false ∧
      run P j s = PMF.pure z ∧ Span w z.pc P s z j ∧
      SameOutside (footprint p) s.mem z.mem ∧ PrefixIn counter s.mem j (footprint p) ∧
      WritePrefix P s j (footprint p) ∧ Preserved s P j p base xs.length ∧
      AccessBelow P s j (top p base xs.length) ∧
      d.Ready z.mem ∧ Measured w (countBits b) z.mem p (scheduleCount d.n d.v xs) ∧
      z.time ≤ s.time + bitCost d.n (countBits b) (addressBits (top p base xs.length))
        (addressBits s.pc) (fuel d.n xs.length) := by
  obtain ⟨m, j, path, le, ⟨ready, count, _⟩, fr, pre, all⟩ := counter_correct r hv i stream
  obtain ⟨z, mem, pc, running, pure, span, _, wp, seen, _, time⟩ := all P s rfl live placed
  subst m
  rw [counter_size] at pc
  rw [fuel_eq] at le
  exact ⟨j, z, path, le, pc, running, pure, span, fr, pre, wp,
    prefix_preserved stream wp, seen, ready, count, time⟩

/-- If the two pointers also fit b bits, no separate address parameter
is needed to bound the counter's local address width. -/
theorem address_width (s : Stream w b m p base xs) (hp : p < 2^b) (ha : base < 2^b) :
    addressBits (top p base xs.length) ≤ b+2 := by
  have hg := s.length
  apply Nat.size_le.mpr
  rw [top, pow_add]
  omega

#print axioms prefix_preserved
#print axioms counter_placed
#print axioms address_width

end CVPRelease.TileCount
