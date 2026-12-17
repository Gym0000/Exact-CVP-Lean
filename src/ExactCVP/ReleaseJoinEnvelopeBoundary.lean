import ExactCVP.ReleaseJoinEnvelopeDriver

/-!
# Boundary checks at offset 17 with arbitrary incoming memory

The tests below use the relocated fixed program, including the draw.
They distinguish emission from admission, exercise lengths beyond the
quota, and check the physical address written on a signed success.
-/

namespace CVPRelease.JoinEnvelope

open LinftySVP.Algorithm (Program State run)
open GroupGate (Data Input)

/-- Register 249 is stale on a rejection, even if every ID was emitted. -/
theorem Exit.stale {m n k cost : ℕ} {D : Data m n} {P : Program} {s z : State}
    {a : D.Draw} (x : Exit D P s cost a z k) (bad : z.mem 255 = 1) :
    z.mem 249 = s.mem 249 := by
  have high : 258 ≤ D.p := by obtain ⟨_,_,_,_,d,_⟩ := x.via; exact d.high
  have fail : ¬D.Pass a := not_le.mpr (x.failed.mp bad)
  apply x.outside
  intro hit
  rcases Finset.mem_union.mp hit with worker | gate
  · have := BucketJoint.write_cases worker
    have : D.p < BucketDraw.out D.xs.length n D.p := D.past
    omega
  · exact (GroupGate.write_cases gate).elim (fun _ => by omega) (fun h => fail h.1)

namespace Boundary

open GroupGate.Test (emptyDim empty_input host embedded start install_high zeroDraw
  cap_zero singleton_total all_pairs one_run)

theorem host_bits : host.length.size ≤ 10 := by
  rw [host,List.length_append,List.length_append,GroupGate.joint_length,List.length_replicate]
  exact Nat.size_le.mpr (by decide)

theorem empty_widths (s : State) {u : ℕ} (hu : 0 < u) (v : ℕ) :
    let D := emptyDim u v
    D.width (start D s).mem = 0 ∧ ParityRows.magnitudeWidth D.xs.get = 0 := by
  intro D
  have data : Incoming D 0 :=
    incoming_of_entries (fun _ _ i => Fin.elim0 i) (fun _ _ i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  have z := widths (empty_input s hu v) data
  exact ⟨Nat.eq_zero_of_le_zero z.1,Nat.eq_zero_of_le_zero z.2⟩

def allowance (u v : ℕ) :=
  (512 + u + v + 1) * unitCost (10 + ShortBits.width u + ShortBits.width v)

theorem empty_contract (s : State) {u : ℕ} (hu : 0 < u) (v : ℕ) :
    let D := emptyDim u v
    Contract D host (start D s) (allowance u v) := by
  intro D
  have n₁ : D.u = u := List.length_replicate
  have n₂ : D.v = v := List.length_replicate
  have input : Input D (start D s).mem := empty_input s hu v
  have d : Sizes D host.length (10 + u.size + v.size) := by
    have hp : D.p.size ≤ 10 := Nat.size_le.mpr (by decide : 258 < 2^10)
    have := host_bits
    refine ⟨Nat.zero_le _,Nat.zero_le _,by omega,by rw [n₁]; omega,by rw [n₂]; omega,
      by omega,(width_iff input).mp ?_⟩
    rw [(empty_widths s hu v).1]
    exact Nat.zero_le _
  have c := physical input d rfl embedded
  change Contract D host (start D s) ((D.Q + D.u + D.v + 1) * _) at c
  rw [allowance,ShortBits.width_eq,ShortBits.width_eq]
  rwa [cap_zero,n₁,n₂] at c

/-- The first list alone exceeds the quota. An all-collision draw
produces an untruncated square count but consumes zero ID slots. -/
theorem left_overflow (s : State) {u : ℕ} (big : 512 < u) :
    let D := emptyDim u 0
    let a := zeroDraw D
    ∃ z k, Exit D host (start D s) (allowance u 0) a z k ∧ z.pc = 787 ∧
      z.mem 252 = ((u*u : ℕ) : ℤ) ∧ z.mem 254 = 0 ∧ z.mem 255 = 1 ∧
      D.next a = D.base ∧ (∀ j ≥ D.base, z.mem j = s.mem j) ∧
      (Guest.Clean D.p s.mem → Guest.Clean D.base z.mem) := by
  intro D a
  have pos : 0 < u := by omega
  obtain ⟨z,k,x⟩ := (empty_contract s pos 0).realize a
  have count : D.K a = u*u := all_pairs (u := u) (0 : Spec.Coeff 0) (r := BucketDraw.k D.u) 0
  have excess : D.Q < D.K a := by
    rw [count,cap_zero]
    exact big.trans_le (Nat.le_mul_of_pos_left u pos)
  obtain ⟨off,bad,stop⟩ := x.absent excess
  have saved (j) (hj : D.base ≤ j) : z.mem j = s.mem j := by
    have hi : 256 < j := (show 256 < D.p from show 256 < 258 by decide).trans_le (D.past.le.trans hj)
    exact (x.above j (stop.symm ▸ hj)).trans (install_high D _ j hi)
  exact ⟨z,k,x,x.pc,x.output.count.trans (congrArg Nat.cast count),off,bad,stop,saved,
    fun clean j hj => (saved j hj).trans (clean j (D.past.le.trans hj))⟩

def miss (D : Data 0 0) : D.Draw := (0,fun _ => 1)

theorem miss_zero (D : Data 0 0) (large : 2 ≤ D.u) : D.K (miss D) = 0 := by
  have pos : 0 < BucketDraw.k D.u := Nat.log_pos (by decide) large
  have nil : TileRows.hashPairs (miss D) D.xs = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨a,b⟩ h
    have eq := ((TileRows.mem_hashPairsWith id (miss D) D.xs a b).mp h).2.2
    have neq := congrFun eq ⟨0,pos⟩
    simp [miss] at neq
  exact List.length_eq_zero_iff.mpr nil

/-- The same oversized first list can instead have K = 0. Emission is
enabled, yet the gate rejects and leaves 249 at its arbitrary old value. -/
theorem left_miss (s : State) {u : ℕ} (big : 512 < u) :
    let D := emptyDim u 0
    let a := miss D
    ∃ z k, Exit D host (start D s) (allowance u 0) a z k ∧
      z.mem 252 = 0 ∧ z.mem 254 = 1 ∧ z.mem 255 = 1 ∧
      z.mem 249 = s.mem 249 ∧ D.next a = D.base := by
  intro D a
  have len : D.u = u := List.length_replicate
  obtain ⟨z,k,x⟩ := (empty_contract s (u := u) (by omega) 0).realize a
  have zero : D.K a = 0 := miss_zero D (by omega)
  have yes : D.K a ≤ D.Q := zero.le.trans (Nat.zero_le _)
  have large : D.Q < D.u := by rw [cap_zero,len]; exact big
  obtain ⟨bad,next⟩ := x.oversize (.inl large)
  have e : D.e a = 0 := (ite_eq_left yes).trans zero
  refine ⟨z,k,x,x.output.count.trans (by rw [zero,Nat.cast_zero]),
    x.output.emit.trans (ite_eq_left yes),bad,?_,by rw [next,e,Nat.mul_zero,Nat.add_zero]⟩
  exact (x.stale bad).trans (by simp [start,GroupGate.Test.install,Finsupp.update_apply])

/-- With one first row the draw is deterministic. Exactly one ID pair
is retained on rejection, even for a second list longer than the quota. -/
theorem right_large (s : State) {v : ℕ} (big : 512 < v) :
    let D := emptyDim 1 v
    let a := zeroDraw D
    ∃ z k, run host k (start D s) = PMF.pure z ∧ Exit D host (start D s) (allowance 1 v) a z k ∧
      z.mem 254 = 1 ∧ z.mem 255 = 1 ∧ D.next a = D.base+2 ∧
      z.mem 249 = s.mem 249 ∧ ∀ j ≥ D.base+2, z.mem j = s.mem j := by
  intro D a
  have input := empty_input s (by decide : 0 < 1) v
  obtain ⟨z,k,det,o⟩ := one_run input rfl rfl embedded a
  have x := exit_of_outcome input (empty_contract s (by decide : 0 < 1) v).toEstimate o
  have large : D.Q < D.v := by rw [cap_zero,show D.v = v from List.length_replicate]; exact big
  obtain ⟨bad,stop⟩ := x.oversize (.inr large)
  have count : D.K a = 1 := rfl
  have ok : D.K a ≤ D.Q := by rw [count,cap_zero]; decide
  have e : D.e a = 1 := (ite_eq_left ok).trans count
  have next : D.next a = D.base+2 := by rw [stop,e,Nat.mul_one]
  refine ⟨z,k,det,x,x.output.emit.trans (ite_eq_left ok),bad,next,
    (x.stale bad).trans (by simp [start,GroupGate.Test.install,Finsupp.update_apply]),?_⟩
  intro j hj
  have hi : 256 < j := (show 256 < D.p from show 256 < 258 by decide).trans_le
    (D.past.le.trans ((Nat.le_add_right ..).trans hj))
  exact (x.above j (next.symm ▸ hj)).trans (install_high D _ j hi)

end Boundary
end CVPRelease.JoinEnvelope
