import ExactCVP.ReleaseRepeatLoop

/-!
# Pathwise accounting for the returning loop

The exact bill uses the clock difference of each physical invocation.
The uniform estimate pays the single-call allowance once per traversal
and charges the encoded target even for untaken jumps.
-/
namespace CVPRelease.Repeat

open LinftySVP.Algorithm CVPRelease.Flow

def bill (pc n p L : ℕ) (vs : List Visit) :=
  entryCost pc n L + (vs.map (Visit.cost pc p)).sum +
    finishCost pc n L (Vote.tally (replies vs))

def tickBill (L : ℕ) (vs : List Visit) :=
  5 + (vs.map Visit.ticks).sum + finishTicks L (Vote.tally (replies vs))

def overhead (pc p L : ℕ) :=
  86 + addressBits (pc+5) + addressBits p + 3 * addressBits L

def finishBudget (pc n L : ℕ) :=
  88 + addressBits (pc+5) + addressBits (endPC pc n) + 5 * addressBits L

def time (F p pc n l T L : ℕ) :=
  entryCost pc n L +
    L * (BoolCall.time F (callPC pc) n l T + overhead pc p L) +
    finishBudget pc n L

variable {H G : Program} {pc n F p L T r c : ℕ} {x : List Bool} {s : State}
    {v : Visit} {z : Exit (List Visit)}

theorem History.length (h : History H G F p L s x T z) : z.value.length = L := by
  obtain ⟨_, _, _, tr, rfl⟩ := h
  exact tr.length

theorem History.each (h : History H G F p L s x T z) :
    ∀ v ∈ z.value, Visit.Valid H G s.pc F p x T v ∧ v.count + v.remaining ≤ L := by
  obtain ⟨_, _, _, tr, rfl⟩ := h
  exact tr.each

theorem History.exact (h : History H G F p L s x T z) :
    z.state.time = s.time + bill s.pc G.length p L z.value ∧
    z.ticks = tickBill L z.value := by
  obtain ⟨t, w, path, tr, rfl⟩ := h
  obtain ⟨clock, ticks⟩ := tr.exact
  simp only [Nat.zero_add, observed] at clock ticks
  simp only [Exit.after, bill, tickBill, clock, ticks, path.time, Nat.add_assoc, and_self]

theorem History.count_le (h : History H G F p L s x T z) : Vote.tally (observed z) ≤ L := by
  apply (Vote.tally_le_length _).trans
  rw [observed, replies, List.length_map, h.length]

theorem visit_bound (ok : Visit.Valid H G pc F p x T v) (cap : v.count + v.remaining ≤ L) :
    v.cost pc p ≤ BoolCall.time F (callPC pc) G.length x.length T + overhead pc p L := by
  have count : addressBits v.count ≤ addressBits L := Nat.size_le_size (by omega)
  have left : addressBits v.remaining ≤ addressBits L := Nat.size_le_size (by omega)
  have bit : v.bit.toNat ≤ 1 := by cases v.bit <;> decide
  have call := ok.bounds.2
  unfold Visit.cost beforeCost updateCost overhead
  omega

theorem finish_bound (pc n : ℕ) (cap : c ≤ L) :
    finishCost pc n L c ≤ finishBudget pc n L := by
  have count : addressBits c ≤ addressBits L := Nat.size_le_size cap
  have diff : bits (margin L c) ≤ addressBits L := by
    apply Nat.size_le_size
    unfold margin
    omega
  have dbl : addressBits (2*c) ≤ addressBits L + 1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    have lt : L < 2 ^ addressBits L := Nat.lt_size_self L
    omega
  unfold finishCost comparePathCost compareCost finishBudget
  split <;> omega

theorem sum_bound {vs : List Visit} {f : Visit → ℕ} {a : ℕ} (le : ∀ v ∈ vs, f v ≤ a) :
    (vs.map f).sum ≤ vs.length * a := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp le
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih tail) head

theorem History.bill_bounds (h : History H G F p L s x T z) :
    bill s.pc G.length p L z.value ≤ time F p s.pc G.length x.length T L ∧
    tickBill L z.value ≤ steps x.length T L := by
  have price := sum_bound (vs := z.value) (f := Visit.cost s.pc p)
    (fun v hv => visit_bound (h.each v hv).1 (h.each v hv).2)
  have ticks := sum_bound (vs := z.value) (f := Visit.ticks) (a := BoolCall.steps x.length T + 4)
    (fun v hv => by
      have le := (h.each v hv).1.bounds.1
      unfold Visit.ticks
      omega)
  rw [h.length] at price ticks
  refine ⟨Nat.add_le_add (Nat.add_le_add_left price _) (finish_bound _ _ h.count_le), ?_⟩
  unfold tickBill steps loopTicks
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add ticks (finishTicks_le ..)) _

theorem History.bounds (h : History H G F p L s x T z) :
    z.state.time ≤ s.time + time F p s.pc G.length x.length T L ∧
      z.ticks ≤ steps x.length T L := by
  rw [h.exact.1, h.exact.2]
  exact ⟨Nat.add_le_add_left h.bill_bounds.1 _, h.bill_bounds.2⟩

/-- The initial setup and the exit are charged separately for zero calls.
For positive L even those two charges fit the linear estimate. -/
theorem time_linear (F p pc n l T L : ℕ) (pos : 0 < L) :
    time F p pc n l T L ≤ L * (BoolCall.time F (callPC pc) n l T +
      246 + 9 * Nat.log 2 L + 4 * addressBits (endPC pc n) + addressBits p) := by
  have test : addressBits (testPC pc n) ≤ addressBits (endPC pc n) :=
    Nat.size_le_size (by unfold endPC; omega)
  have back : addressBits (pc+5) ≤ addressBits (endPC pc n) :=
    Nat.size_le_size (by unfold endPC testPC postPC callPC; omega)
  have log : addressBits L ≤ Nat.log 2 L + 1 := Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) L)
  have once (a : ℕ) : a ≤ L * a := Nat.le_mul_of_pos_left a pos
  calc
    _ ≤ L * (entryCost pc n L + (BoolCall.time F (callPC pc) n l T + overhead pc p L) +
        finishBudget pc n L) := by
      rw [Nat.mul_add, Nat.mul_add]
      exact Nat.add_le_add (Nat.add_le_add (once _) le_rfl) (once _)
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      unfold entryCost setupCost overhead finishBudget
      omega

/-- The peak estimate uses the actual elapsed clock before replacing it
by the uniform bound. -/
theorem Recorded.peak {μ : PMF (Exit (List Visit))} (h : Recorded H G F p L s x T μ)
    (wf : WellFormed s) (hz : z ∈ μ.support) :
    z.state.peak ≤ s.peak + 2 * (z.state.time - s.time) ∧
    z.state.peak ≤ s.peak + 2 * time F p s.pc G.length x.length T L := by
  have peak := peak_le_initial_plus_twice_elapsed H _ s _ wf (h.physical.physical z hz)
  have le := (h.valid z hz).bounds.1
  exact ⟨peak, by omega⟩

#print axioms History.exact
#print axioms History.bounds
#print axioms time_linear
#print axioms Recorded.peak

end CVPRelease.Repeat
