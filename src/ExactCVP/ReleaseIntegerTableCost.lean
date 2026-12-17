import ExactCVP.ReleaseIntegerTableRow

/-!
# A charged row in an arbitrary caller

The intermediate state is the actual state six instructions after entry.
The first summand charges the operations on the original fields. The second
uses the physical fetch trace of the Gaussian code at its placing address.
-/

namespace CVPRelease.IntegerTable

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits)
open Suffix (minimum lookup)

variable {P : Program} {s z : State} {N b w t d : ℕ} {v : Fin N → ℚ} {Q : ℚ}

/-- Only the new values of 211 and 212 need space bounds. -/
private def SmallWrites (d : ℕ) : Ops → Memory → Prop
  | [], _ => True
  | op :: ops, m =>
    let o := op.lower bank 0
    let n := o.eval m false
    o.writeAddress m ∈ ({211, 212} : Finset ℕ) ∧ bits (n (o.writeAddress m)) ≤ d ∧
      SmallWrites d ops n

private theorem block_space {entry : State} {ops : Ops}
    (old : ∀ i, s.mem i = entry.mem i ∨ i ∈ ({211, 212} : Finset ℕ) ∧ bits (s.mem i) ≤ d)
    (peak : s.peak ≤ max entry.peak (space entry.mem + 2*(d+10)))
    (values : SmallWrites d ops s.mem) (clean : coinFree (lowered (block ops)) = true)
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered (block ops)) s.pc))
    (path : run P ops.length s = PMF.pure z) :
    z.peak ≤ max entry.peak (space entry.mem + 2*(d+10)) ∧
      space z.mem ≤ space entry.mem + 2*(d+10) := by
  have size {m : Memory}
      (words : ∀ i, m i = entry.mem i ∨ i ∈ ({211, 212} : Finset ℕ) ∧ bits (m i) ≤ d) :
      space m ≤ space entry.mem + 2*(d+10) := by
    apply ExpLoop.space_changes (d := d) ({211, 212} : Finset ℕ)
    intro i
    rcases words i with eq | ⟨hi, small⟩
    · exact Or.inl eq
    · refine Or.inr ⟨hi, ?_, small⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      exact Nat.size_le_size (show i ≤ 256 by omega)
  induction ops generalizing s with
  | nil =>
    have same : s = z := ExpLoop.same_state path
    subst z
    exact ⟨peak, size old⟩
  | cons op ops ih =>
    obtain ⟨rest, tail, next⟩ := ExpLoop.block_tail clean live code path
    let o := op.lower bank 0
    let m := o.eval s.mem false
    have small (i : ℕ) : m i = entry.mem i ∨ i ∈ ({211, 212} : Finset ℕ) ∧ bits (m i) ≤ d := by
      by_cases hi : i = o.writeAddress s.mem
      · subst i
        exact Or.inr ⟨values.1, values.2.1⟩
      · unfold m
        rw [o.eval_preserves s.mem false i hi]
        exact old i
    exact ih small (max_le peak ((size small).trans (le_max_right ..))) values.2.2
      rest rfl tail next

theorem prepare_space {u lo : ℚ} (a : RowInputs s.mem b u lo Q)
    (hu : ratBits u ≤ w) (hl : ratBits lo ≤ w) (ht : ratBits Q ≤ t)
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered (block rowOps)) s.pc))
    (path : run P 6 s = PMF.pure z) :
    z.peak ≤ max s.peak (space s.mem + 2*(coinWidth w t+10)) ∧
      space z.mem ≤ space s.mem + 2*(coinWidth w t+10) := by
  apply block_space (s := s) (ops := rowOps) (fun _ => Or.inl rfl)
    (le_max_left ..) _ rfl live code path
  obtain ⟨l, r, g, x, d, y⟩ := row_products hu hl ht
  unfold exponentNum gap at x
  unfold exponentDen at y
  unfold gap at g
  simp [SmallWrites, rowOps, Named.Op.lower, Op.eval, Op.writeAddress, Finsupp.update_apply,
    a.scoreNum, a.scoreDen, a.minNum, a.minDen, a.scaleNum, a.scaleDen, l, r, g, x, d, y]

/-- Exact clock and return equations including the six integer operations.
All input fields persist through every prefix. The peak bound includes
the caller’s initial peak and arbitrary pre-existing memory. -/
theorem row_execution (hN : 0 < N) (hQ : 0 < Q) (hv : ∀ i, ratBits (v i) ≤ w)
    (ht : ratBits Q ≤ t) (hb : 0 < b) (i : Fin N)
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered rowText) s.pc))
    (a : RowInputs s.mem b (v i) (minimum v hN) Q) :
    let lo := minimum v hN
    let B := coinWidth w t + b
    let n := GaussRAM.steps b (exponentNum (v i) lo Q) (exponentDen (v i) lo Q)
    ∃ q z : State,
      run P 6 s = PMF.pure q ∧ q.pc = s.pc + 6 ∧ q.halted = false ∧
      CoinInputs q.mem b (v i) lo Q ∧ run P n q = PMF.pure z ∧
      run P (6+n) s = PMF.pure z ∧ 6+n ≤ 201*b + 532 ∧
      z.pc = s.pc + 117 ∧ z.halted = false ∧ z.mem 20 = (lookup (build v hN Q b) i : ℤ) ∧
      SameOutside rowWrites s.mem z.mem ∧ PrefixIn rowText s.mem (6+n) rowWrites ∧
      WritePrefix P s (6+n) rowWrites ∧
      (∀ j ≤ 6+n, ∀ u ∈ (run P j s).support,
        SameOutside rowWrites s.mem u.mem ∧ RowInputs u.mem b (v i) lo Q) ∧
      LinkedBounds.PrefixBounds P s (6+n) 258 ((GaussRAM.window B).env (s.pc+117)).width ∧
      (∃ trace op, GaussRAM.PriceTrace P q z n trace op ∧
        z.time = s.time + ExpLoop.blockCharge rowOps s.mem +
          ∑ j ∈ Finset.range n, instructionCost (trace j).mem (op j)) ∧
      z.peak ≤ max s.peak (space s.mem + 2*(coinWidth w t+10) + 19*(2*GaussRAM.width B+11)) ∧
      z.time ≤ s.time + GaussRAM.unitCost B (addressBits (max 258 (s.pc+117))) * (6+n) ∧
      z.time ≤ s.time + GaussRAM.unitCost B (addressBits (max 258 (s.pc+117))) *
        (201*b + 532) := by
  intro lo B n
  have start := prepare_exact (GaussRAM.window_room _) (room_for_products w t b)
    a (hv i) (minimum_width hN hv) ht
  obtain ⟨q, first⟩ := start.placed live code.first (L := s.pc+117)
    (by change s.pc + 6 ≤ s.pc + 117; omega)
  have charge := ExpLoop.block_charge (ops := rowOps) rfl live code.first first.span.run
  have space₁ := prepare_space a (hv i) (minimum_width hN hv) ht live code.first first.span.run
  have atCoin : At P q.pc (fragment ctl (lowered GaussRAM.text) q.pc) := by
    rw [first.pc]
    exact code.second
  obtain ⟨z, k, countCoin, _, tail, _, _, _, _, _, _, _, _, _, price, peak, _⟩ :=
    execution hN hQ hv ht hb i first.live atCoin first.value
  subst k
  obtain ⟨m, path, value, frame, pre⟩ := row_exact hN hQ hv ht hb i a
  obtain ⟨z', mem, pc, running, all⟩ := path s rfl
  have span := all P live code (s.pc+117) (by rw [row_size])
  have both : run P (6+n) s = PMF.pure z := by rw [run_add, first.span.run, PMF.pure_bind, tail]
  have same := ExpLoop.same_state (span.run.symm.trans both)
  subst z'
  have written := pre P s rfl live code
  have count := rowSteps_le b (v i) lo Q
  refine ⟨q, z, first.span.run, first.pc, first.live, first.value, tail, both, count, pc,
    running live, mem.symm ▸ value, mem.symm ▸ frame, pre, written, ?_, span.prefix,
    ?_, ?_, span.time, span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ count) _)⟩
  · intro j hj u hu
    have fr := written.frame j hj u hu
    exact ⟨fr, a.frame fr⟩
  · obtain ⟨trace, op, fetch, time⟩ := price
    exact ⟨trace, op, fetch, by rw [time, charge]⟩
  · refine peak.trans (max_le (space₁.1.trans ?_) ?_)
    · exact max_le_max le_rfl (Nat.le_add_right ..)
    · exact (Nat.add_le_add_right space₁.2 _).trans (le_max_right ..)

#print axioms SmallWrites
#print axioms block_space
#print axioms prepare_space
#print axioms row_execution

end CVPRelease.IntegerTable
