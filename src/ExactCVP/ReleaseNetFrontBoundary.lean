import ExactCVP.ReleaseNetFrontCost

/-! # Boundary executions for every physical tape -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.NetFront
open NetTape (Bits Tape binBits unpack)

variable {w : Window} {m z : LinftySVP.Algorithm.Memory} {p n H k l : ℕ} {x : Tape n H}

variable {d : ℕ}

theorem zero_magnitude (hj : v x = 0) :
    multiplier x = if sign x then -1 else 1 := by
  have val : (NetTape.word (magnitudePrefix x)).val = 0 := by
    have h : (NetTape.word (magnitudePrefix x)).val < 2 ^ v x :=
      (NetTape.word (magnitudePrefix x)).isLt
    rw [show (2:ℕ) ^ v x = 1 by rw [hj, pow_zero]] at h
    omega
  have one : absCandidate x = 1 := by
    rw [absCandidate, Range.candidate_eq, val, hj, pow_zero, Nat.add_zero]
  rw [multiplier_eq, one, Nat.cast_one]

theorem zero_bins (x : Tape n 0) : u x = 0 ∧ v x = 0 := by
  have h : binBits 0 = 0 := Nat.eq_zero_of_le_zero (bin_le 0)
  have hu : u x < 2 ^ binBits 0 := (NetTape.word (firstBits x)).isLt
  have hv : v x < 2 ^ binBits 0 := (NetTape.word (secondBits x)).isLt
  rw [h, pow_zero] at hu hv
  omega

/-- A sign is still read at j = 0, including either choice of sign.
The magnitude loop performs no load in this case. -/
theorem zero_j (A : Spec.Basis d n) (b : Bounds w p n H) (e : Entry m p x)
    (hu : u x ≤ H) (hj : v x = 0) :
    ∃ z, Ticket.Path w writes frontText m z (25*binBits H + 15*u x + 324) (reads p x) ∧
      (reads p x).map Prod.fst = List.range' p (2 * binBits H) ++
        (List.range' (modPtr p H) (u x + 16) ++ [signPtr p n H]) ∧
      Result p x z ∧ z 220 = 1 ∧ z 222 = (if sign x then -1 else 1) ∧
      continuation A H z = NetTape.prepare A H x := by
  obtain ⟨z, f, r⟩ := front_path b e
  have hv : v x ≤ H := by omega
  have out := r.good ⟨hu, hv⟩
  have clock : ticks x = 25*binBits H + 15*u x + 324 := by
    rw [ticks, guardTicks, ite_eq_left hu, ite_eq_left hv]
    omega
  rw [clock] at f
  refine ⟨z, f, ?_, r, out.active, out.multiplier.trans (zero_magnitude hj), r.prepare A⟩
  rw [reads_addresses, ite_eq_left (And.intro hu hv), hj]
  rfl

/-- At height zero the two bin words are empty. The offset is sixteen
bits long and the reserved block has exactly seventeen bits per coordinate. -/
theorem zero_height (A : Spec.Basis d n) {x : Tape n 0}
    (b : Bounds w p n 0) (e : Entry m p x) :
    ∃ z, Ticket.Path w writes frontText m z 324 (reads p x) ∧
      (reads p x).map Prod.fst = List.range' p 16 ++ [p+16+n*17] ∧
      Result p x z ∧ z 213 = 0 ∧ z 214 = 0 ∧ z 215 = 0 ∧ z 220 = 1 ∧
      z 221 = (Range.candidate 16 (NetTape.offset 16 (offsetBlock x)) : ℤ) ∧
      z 222 = (if sign x then -1 else 1) ∧ z 223 = ((p+16 : ℕ) : ℤ) ∧
      z 224 = ((n*17 : ℕ) : ℤ) ∧ continuation A 0 z = NetTape.prepare A 0 x := by
  obtain ⟨hu, hv⟩ := zero_bins x
  obtain ⟨z, f, log, r, flag, a, plan⟩ := zero_j A b e hu.le hv
  have len : binBits 0 = 0 := Nat.eq_zero_of_le_zero (bin_le 0)
  rw [len, hu] at f
  refine ⟨z, f, ?_, r, ?_, ?_, ?_, flag, ?_, a, ?_, ?_, plan⟩
  · simpa [modPtr, signPtr, resPtr, Residue.budget, len, hu] using log
  · rw [r.size, len, Nat.cast_zero]
  · rw [r.left, hu, Nat.cast_zero]
  · rw [r.right, hv, Nat.cast_zero]
  · rw [(r.good ⟨hu.le, hv.le⟩).modulus, modulus, hu]
  · simp [r.residue, resPtr, modPtr, len]
  · simp [r.reserved, Residue.budget]

/-- Both failure cases retain the two decoded words and even the exact
reservation. They do not read any of the three later blocks. -/
theorem invalid_bins (A : Spec.Basis d n) (b : Bounds w p n H) (e : Entry m p x)
    (invalid : H < u x ∨ H < v x) :
    ∃ z, Ticket.Path w writes frontText m z
        (25*binBits H + (if u x ≤ H then 44 else 43)) (binReads p x) ∧
      Result p x z ∧ z 220 = 0 ∧ z 221 = 0 ∧ z 222 = 0 ∧
      NetTape.prepare A H x = .padding ∧ continuation A H z = .padding := by
  obtain ⟨z, f, r⟩ := front_path b e
  have clock : ticks x = 25*binBits H + (if u x ≤ H then 44 else 43) := by
    unfold ticks guardTicks
    split_ifs <;> omega
  have bad := r.bad invalid
  have pad := (r.padding_prepare A).mp bad.active
  rw [clock, reads, ite_eq_right (show ¬(u x ≤ H ∧ v x ≤ H) by omega), List.append_nil] at f
  exact ⟨z, f, r, bad.active, bad.modulus, bad.multiplier, pad, (r.prepare A).trans pad⟩

/-- Empty rank leaves a genuine empty reservation, and may still have an active flag. -/
theorem zero_rank (A : Spec.Basis d 0) {x : Tape 0 H}
    (b : Bounds w p 0 H) (e : Entry m p x) :
    Runs w frontText m (budget H) writes (fun z => Result p x z ∧ z 224 = 0 ∧
      (continuation A H z).query? = none ∧ (z 220 = 0 ↔ continuation A H z = .padding)) := by
  apply (front_runs b e).result
  intro z _ r
  rw [r.prepare A]
  exact ⟨r, by simp [r.reserved, Residue.budget], NetTape.rank_zero A H x, r.padding_prepare A⟩

#print axioms zero_j
#print axioms zero_height
#print axioms invalid_bins
#print axioms zero_rank
end CVPRelease.NetFront
