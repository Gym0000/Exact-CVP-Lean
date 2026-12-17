import ExactCVP.ReleaseDockResources

/-!
# Address bounds for more than one call

These facts concern only addresses and static write sets. They do not
execute or make any assumption about a decision service.
-/

namespace CVPRelease.Dock

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {src base base' N N' h h' w : ℕ} {A B C : HighBits.Edge N}

/-- An exact base-independent stride for reserving another call's workspace. -/
theorem offset (base N h : ℕ) :
    bank base N h = base + bank 0 N h ∧ bank base N h - base = bank 0 N h := by
  have eq := (relocate base 0 N h).2.2
  rw [Nat.add_zero] at eq
  exact ⟨eq, by omega⟩

theorem padding_mono (dim : N ≤ N') (ht : h ≤ h') :
    padSize N h ≤ padSize N' h' ∧ Walk.multiplierBits N h ≤ Walk.multiplierBits N' h' := by
  have le : ShiftBlock.padArg N h ≤ ShiftBlock.padArg N' h' :=
    Nat.sub_le_sub_right (max_le_max le_rfl (max_le_max dim ht)) 1
  have digits := Nat.size_le_size le
  rw [ShiftBlock.pad_eq, ShiftBlock.pad_eq, ShiftBlock.mult_eq, ShiftBlock.mult_eq]
  exact ⟨Nat.pow_le_pow_right (by decide) digits, by omega⟩

theorem addresses_mono (start : base ≤ base') (dim : N ≤ N') (ht : h ≤ h') :
    dst base N ≤ dst base' N' ∧ p base N h ≤ p base' N' h' ∧
    bank base N h ≤ bank base' N' h' := by
  obtain ⟨side,len⟩ := padding_mono dim ht
  have field : dst base N ≤ dst base' N' :=
    Nat.add_le_add start (Nat.mul_le_mul_left _ (Nat.mul_le_mul dim dim))
  have count : OutStream.zwtCount (padSize N h) ≤ OutStream.zwtCount (padSize N' h') :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul side side)) _
  have header : p base N h ≤ p base' N' h' := Nat.add_le_add field count
  have payload : reserve (padSize N h) (Walk.multiplierBits N h) ≤
      reserve (padSize N' h') (Walk.multiplierBits N' h') :=
    Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 22 len) _) count
  exact ⟨field, header, Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right header _) payload) len⟩

theorem stride_size (N h : ℕ) :
    (bank 0 N h).size ≤ 3 * max N.size h.size + 28 := by
  have a := bank_size 0 N h
  rw [show (0 : ℕ).size = 0 from rfl, Nat.max_eq_right (Nat.zero_le _)] at a
  exact a

/-- If the caller has already advanced far into memory, relocation costs
at most one extra bit above the larger of the base and stride widths. -/
theorem relative_width (base N h : ℕ) :
    base.size ≤ (bank base N h).size ∧
    (bank base N h).size ≤ max base.size (3 * max N.size h.size + 28) + 1 := by
  rw [(offset base N h).1]
  exact ⟨Nat.size_le_size (Nat.le_add_right ..), (WalkFinish.sum_size ..).trans
    (Nat.add_le_add_right (max_le_max le_rfl (stride_size N h)) _)⟩

/-- One address ceiling for calls with different heights and relocated bases.
The height ceiling here is a bound in the proof, never a machine argument. -/
theorem Ready.ceiling {u : Memory} (out : Ready src base w A B C u) (le : base ≤ base') :
    let h := height (encode A B C)
    let top := base' + bank 0 N (ShiftBlock.edgeWidth w N)
    bank base N h ≤ top ∧ top.size ≤ base'.size + 3*w + 9*N.size + 43 := by
  intro h top
  have eq : top = bank base' N (ShiftBlock.edgeWidth w N) := (offset ..).1.symm
  rw [eq]
  exact ⟨(addresses_mono le le_rfl out.shifted.heightBound).2.2, bank_le le_rfl le_rfl⟩

/-- Even the continuation's entire static return allowance above the
register file belongs to the half-open interval from dst to bank. -/
theorem cycle_region {i : ℕ} (hi : 257 ≤ i)
    (hit : i ∈ Cycle.writes (dst base N) (p base N h) (p base N h) N h) :
    dst base N ≤ i ∧ i < bank base N h := by
  have a : dst base N + OutStream.zwtCount (padSize N h) = p base N h := rfl
  have b := wire_fits base N h
  have c := dst_lt_p base N h
  simp only [Cycle.writes, Cycle.allowance, Finset.mem_union, VoteEnter.mem_allowance,
    WalkAdvance.mem_writes, WalkFinish.mem_writes, WalkInit.mem_writes, Repeat.mem_scratch] at hit
  omega

/-- A caller can combine the two static frames without losing the original
signed tables. The setup registers are below the minimum source address. -/
theorem source_disjoint (hs : 258 ≤ src) (ordered : src + 3*(N*N) ≤ base) (h : ℕ) :
    Disjoint (rg src (3*(N*N))) (writes base N ∪
      Cycle.writes (dst base N) (p base N h) (p base N h) N h) := by
  apply Finset.disjoint_left.mpr
  intro i hi hit
  rw [mem_rg] at hi
  have := base_le_dst base N
  rcases Finset.mem_union.mp hit with localHit | later
  · rw [mem_writes] at localHit
    omega
  · have := (cycle_region (by omega : 257 ≤ i) later).1
    omega

theorem preserve_signed {m u : Memory} (hs : 258 ≤ src) (ordered : src + 3*(N*N) ≤ base)
    (signed : BlockABI.SignedAt m src A B C)
    (fr : SameOutside (writes base N ∪
      Cycle.writes (dst base N) (p base N h) (p base N h) N h) m u) :
    BlockABI.SignedAt u src A B C :=
  ShiftBlock.signed_frame signed fun i hi =>
    fr i (Finset.disjoint_left.mp (source_disjoint hs ordered h) hi)

#print axioms offset
#print axioms addresses_mono
#print axioms stride_size
#print axioms relative_width
#print axioms Ready.ceiling
#print axioms cycle_region
#print axioms source_disjoint
#print axioms preserve_signed

end CVPRelease.Dock
