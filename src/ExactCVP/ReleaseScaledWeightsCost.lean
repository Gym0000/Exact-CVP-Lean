import ExactCVP.ReleaseScaledWeightsPlaced

/-!
# Bounds at the caller's address and program counter

Here `a`, `c` and `L` are the bit lengths of the base, the PC and the
child count. Only the linear factor outside `feePoly` uses the count itself.
-/

namespace CVPRelease.ScaledWeights

open LinftySVP.Algorithm (Memory State Program space)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open WeightJoin (Execution scoreBase limit window ticks writes text quartic
  addrWidth wordBound budget)

def addressPoly (a m h L c : ℕ) := a + m + h + L + c + 9

def wordPoly (a m h L w e f b c : ℕ) :=
  quartic (2 * (4*w+2*h+m+2+2*e) + f + 1 + b) + addressPoly a m h L c + 2

def feePoly (a m h L w e f b c : ℕ) :=
  (1 + 3*addressPoly a m h L c + (wordPoly a m h L w e f b c + 1)^2) *
    (m*(10*h+17) + 201*b + 596)

theorem address_le (p m h N pc : ℕ) :
    addrWidth p m h N pc ≤ addressPoly p.size m h N.size pc.size := by
  have hm : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  have hh : h.size ≤ h := Nat.size_le.mpr Nat.lt_two_pow_self
  exact (WeightJoin.addr_le ..).trans (by unfold addressPoly; omega)

theorem word_le (p m h N w e f b pc : ℕ) :
    wordBound p m h N w e f b pc ≤ wordPoly p.size m h N.size w e f b pc.size := by
  rw [wordBound, WeightJoin.width_eq, wordPoly]
  have hm : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  have hh : h.size ≤ h := Nat.size_le.mpr Nat.lt_two_pow_self
  refine Nat.add_le_add_right (Nat.add_le_add ?_ (address_le ..)) _
  have mono : Monotone quartic := by
    intro x y le
    unfold quartic
    gcongr
  exact mono (by omega)

theorem fee_le (p m h N w e f b pc : ℕ) :
    budget p m h N w e f b pc ≤ (N+1) * feePoly p.size m h N.size w e f b pc.size := by
  rw [budget, WeightJoin.unitCost, WeightJoin.ticks_eq, feePoly, Nat.mul_left_comm (N+1)]
  apply Nat.mul_le_mul
  · have ha := address_le p m h N pc
    have hw := word_le p m h N w e f b pc
    exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)
  · rw [Nat.add_mul, Nat.one_mul]
    omega

variable {P : Program} {s z : State} {j p m h N w e f b : ℕ} {post keep : Memory → Prop}

/-- Convert the very same execution to the physical return interface used by
EndLeaf. This gives first return, exact prefix meters and sequencing. -/
theorem charged (x : Execution P s z j p m h N w e f b post keep) (live : s.halted = false) :
    let o := scoreBase p m h N
    PickRow.Charged (window o N w m h e f b) P text s z j (ticks m h N b)
      ((N+1)*feePoly p.size m h N.size w e f b s.pc.size) (writes o N) := by
  intro o
  have ret : PickRow.Return (window o N w m h e f b) text s z j (writes o N) :=
    ⟨live, x.call.steps, x.call.pc, x.call.live, x.call.frame, x.call.written,
      fun host code L fit => ((x.call.placed host code).2.2.2.2.2 L fit).1⟩
  exact ret.charge WeightJoin.clean x.call.count (fee_le ..) x.here

theorem polynomial (x : Execution P s z j p m h N w e f b post keep) :
    let B := wordPoly p.size m h N.size w e f b s.pc.size
    let cost := (N+1)*feePoly p.size m h N.size w e f b s.pc.size
    PrefixBounds P s j (limit (scoreBase p m h N) N) B ∧
    z.time ≤ s.time + cost ∧ z.peak ≤ max s.peak (space s.mem + 2*cost) := by
  intro B cost
  have fee := fee_le p m h N w e f b s.pc
  exact ⟨x.words.mono le_rfl (word_le ..), x.time.trans (Nat.add_le_add_left fee _),
    x.peak_budget.trans (max_le_max_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left 2 fee) _))⟩

#print axioms addressPoly
#print axioms wordPoly
#print axioms feePoly
#print axioms address_le
#print axioms word_le
#print axioms fee_le
#print axioms charged
#print axioms polynomial

end CVPRelease.ScaledWeights
