import ExactCVP.ReleaseNetFrontTrace

/-! # Sparse space and time at every physical prefix -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm renaming Program → RAMProgram, State → RAMState, Instr → RAMInstr,
  run → ramRun, step → ramStep, space → ramSpace, bits → ramBits, addressBits → addrBits,
  instructionCost → ramCost, deterministicState → nextState
open LinftySVP.Algorithm.Structured renaming fragment → ramFragment
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.NetFront
open NetTape (Bits Tape binBits unpack)

open LinftySVP.WordRAM.Compiler (InstructionBounds)

variable {w : Window} {p n H : ℕ} {x : Tape n H}
  {P : RAMProgram} {s z y : RAMState}

/-- A word that was actually changed is bounded by the operand envelope
and one possible product. A load instead uses the certified tag trace. -/
private theorem change_step {m : LinftySVP.Algorithm.Memory} {op : RAMInstr} {cells d : ℕ}
    (ok : allowed op = true) (bound : InstructionBounds cells d m op)
    (large : 2 ≤ d) (load : ∀ dst ptr, op = .load dst ptr → ramBits (m (m ptr).toNat) ≤ 2)
    (pc a : ℕ) :
    (op.exec pc m).2 a = m a ∨ ramBits ((op.exec pc m).2 a) ≤ 2*d+1 := by
  have update (r : ℕ) (t : ℤ) (small : ramBits t ≤ 2*d+1) :
      (m.update r t) a = m a ∨ ramBits ((m.update r t) a) ≤ 2*d+1 := by
    by_cases h : a = r
    · right
      simpa [h] using small
    · left
      simp [Finsupp.update_apply, h]
  cases op with
  | const r t => exact update r t (bound.2.trans (by omega))
  | add r l b =>
    exact update r _ ((bits_add_bound _ _ bound.2.2.2.1 bound.2.2.2.2).trans (by omega))
  | sub r l b =>
    exact update r _ ((bits_sub_bound _ _ bound.2.2.2.1 bound.2.2.2.2).trans (by omega))
  | mul r l b =>
    exact update r _ ((AtanLoop.product_bits bound.2.2.2.1 bound.2.2.2.2).trans (by omega))
  | ediv r l b =>
    have div : ramBits (m l / m b) ≤ ramBits (m l) := Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)
    exact update r _ ((div.trans bound.2.2.2.1).trans (by omega))
  | load r ptr => exact update r _ ((load r ptr rfl).trans (by omega))
  | jmpPos => exact Or.inl rfl
  | _ => cases ok

def overhead (w : Window) := 20 * (2 * dataWidth w + 11)

namespace Execution

variable (g : Execution w P s z p x)
include g

theorem changed {q : ℕ → RAMState} {ops : ℕ → RAMInstr}
    (tr : Trace P s z (ticks x) w.hi (dataWidth w) q ops) (j : ℕ) (hj : j ≤ ticks x) (a : ℕ) :
    (q j).mem a = s.mem a ∨ ramBits ((q j).mem a) ≤ 2 * dataWidth w + 1 := by
  induction j with
  | zero => rw [tr.start]; exact Or.inl rfl
  | succ j ih =>
    obtain ⟨live, ok, bound⟩ := tr.paid j hj
    have load (dst ptr : ℕ) (he : ops j = .load dst ptr) :
        ramBits ((q j).mem ((q j).mem ptr).toNat) ≤ 2 := by
      apply reads_small (x := x) (p := p) (a := ((q j).mem ptr).toNat)
      exact (g.loads ..).mp ⟨j, hj, q j, tr.toPriceTrace.support (by omega), live,
        dst, ptr, by rw [tr.fetch j hj, he], rfl, rfl⟩
    rw [tr.next j hj]
    rcases change_step ok bound (by unfold dataWidth; omega) load (q j).pc a with same | small
    · exact (ih (by omega)).imp (fun h => same.trans h)
        (fun h => (congrArg ramBits same).trans_le h)
    · exact Or.inr small

theorem storage {j : ℕ} (hj : j ≤ ticks x) (hy : y ∈ (ramRun P j s).support) :
    ramSpace y.mem ≤ ramSpace s.mem + overhead w := by
  obtain ⟨q, ops, tr⟩ := g.trace
  rw [tr.path j hj] at hy
  obtain rfl : y = q j := (PMF.mem_support_pure_iff _ _).mp hy
  rw [overhead, ← writes_card]
  apply ExpLoop.space_changes (d := 2 * dataWidth w + 1)
  intro a
  by_cases h : a ∈ writes
  · rcases g.changed tr j hj a with same | small
    · exact Or.inl same
    · refine Or.inr ⟨h, ?_, small⟩
      rw [mem_writes] at h
      exact Nat.size_le_size (show a ≤ 256 by omega)
  · exact Or.inl (g.toPlaced.during hj (tr.toPriceTrace.support hj) a h)

/-- The old peak, current sparse input space, and all dirty values are
accounted for. Clocks are monotone along the same deterministic trace. -/
theorem resources {j : ℕ} (hj : j ≤ ticks x) (hy : y ∈ (ramRun P j s).support) :
    ramSpace y.mem ≤ ramSpace s.mem + overhead w ∧
    y.peak ≤ max s.peak (ramSpace s.mem + overhead w) ∧
    y.time ≤ s.time + w.unit (s.pc+136) * budget H := by
  refine ⟨g.storage hj hy, ?_⟩
  obtain ⟨q, ops, tr⟩ := g.trace
  rw [tr.path j hj] at hy
  obtain rfl : y = q j := (PMF.mem_support_pure_iff _ _).mp hy
  clear hy
  constructor
  · induction j with
    | zero => rw [tr.start]; exact le_max_left ..
    | succ j ih =>
      have cur := g.storage hj (tr.toPriceTrace.support hj)
      rw [tr.next j hj] at cur ⊢
      exact max_le (ih (by omega)) (cur.trans (le_max_right ..))
  · apply le_trans _ g.charge.2.2
    rw [← tr.finish]
    suffices ∀ i, j ≤ i → i ≤ ticks x → (q j).time ≤ (q i).time from this _ hj le_rfl
    intro i hji hi
    induction i, hji using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih =>
      rw [tr.next i hi]
      exact (ih (by omega)).trans (Nat.le_add_right ..)

theorem peak : z.peak ≤ max s.peak (ramSpace s.mem + overhead w) :=
  (g.resources (y := z) le_rfl (by rw [g.toPlaced.returned]; simp)).2.1

end Execution

#print axioms Execution.changed
#print axioms Execution.storage
#print axioms Execution.resources
#print axioms Execution.peak
end CVPRelease.NetFront
