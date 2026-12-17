import ExactCVP.ReleaseFlexBucketHash

/-!
# Resident data, dynamic addresses and the comparison window

The quota and base are numbers. Only the three tagged arrays and the
thirteen descriptor words are required in memory. The window is a bound
on operand sizes and addresses used in the proof.
-/

namespace CVPRelease.FlexBucket

open LinftySVP.Algorithm (Memory addressBits)
open LinftySVP.Layered.Main
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Pilot

/-- Boolean data supplied to the resident fragment, with an absolute base and quota. -/
structure Batch (u n k : ℕ) where
  p : ℕ
  Q : ℕ
  a : Fin k → Fin n → Bool
  e : Fin k → Bool
  x : Fin u → Fin n → Bool

variable {u n k : ℕ}

namespace Batch
variable (I : Batch u n k)

def ap := I.p
def ep := I.ap + k*n
def xp := I.ep + k
def l := I.xp + u*n
def r := I.l + u
def h := I.r + u
def j := I.h + 2^k + 2^k + u
def out := I.j + 2^k + 2^k + u + 1

def Desc (m : Memory) : Prop :=
  B.desc m u n k I.Q I.ep I.ap I.xp I.l I.r I.h I.j I.out

def Loaded (m : Memory) : Prop :=
  I.Desc m ∧ B.Tagged m I.ap (B.flat I.a) ∧ B.Tagged m I.ep (List.ofFn I.e) ∧
  B.Tagged m I.xp (B.flat I.x)

def f (i : Fin u) := B.hash I.a (I.x i)
def g (i : Fin u) := I.f i ^^^ B.mask I.e
def K := B.cost (2^k) I.f I.g
def trace := B.pairs (2^k) I.f I.g
def emitted := if I.K ≤ I.Q then I.K else 0
def result := if I.K ≤ I.Q then I.trace else []

/-- Register 215 is the success bit. The count survives either branch. -/
def Answer (m : Memory) : Prop :=
  m 213 = (I.out:ℤ) ∧ m 214 = (I.K:ℤ) ∧ m 215 = (if I.K ≤ I.Q then 1 else 0) ∧
  B.PairsAt m I.out I.result

/-- The gap immediately preceding the payload belongs to the caller. -/
def Writes : Finset ℕ :=
  temps ∪ rg 214 2 ∪ rg 220 2 ∪ rg I.l (I.out-1-I.l) ∪ rg I.out (2*I.emitted)

theorem f_lt (i : Fin u) : I.f i < 2^k := (B.hash_keys_lt I.e I.a (I.x i)).1
theorem g_lt (i : Fin u) : I.g i < 2^k := (B.hash_keys_lt I.e I.a (I.x i)).2
theorem trace_length : I.trace.length = I.K := Pilot.length_pairs _ _ _
theorem K_le : I.K ≤ u*u := B.count_cost_bound _ _ _
theorem emitted_le : I.emitted ≤ min (u*u) I.Q := by
  have := I.K_le
  unfold emitted
  split <;> omega

theorem result_length : I.result.length = I.emitted := by
  unfold result emitted
  split
  · exact I.trace_length
  · rfl

theorem result_spec :
    I.result.Nodup ∧ I.result.length ≤ I.Q ∧
      ∀ i j, (i,j) ∈ I.result ↔ I.K ≤ I.Q ∧ I.f i ^^^ I.f j = B.mask I.e := by
  have match_iff (i j : Fin u) : (i,j) ∈ I.trace ↔ I.f i ^^^ I.f j = B.mask I.e :=
    Pilot.mem_pairs_xor (I.f_lt i)
  unfold result
  split
  · rename_i ok
    exact ⟨Pilot.nodup_pairs .., I.trace_length.trans_le ok, fun i j => by simp [ok, match_iff]⟩
  · rename_i reject
    simp [reject]

theorem low_l (hp : 258 ≤ I.p) : 257 < I.l := by unfold l xp ep ap; omega
theorem low_h (hp : 258 ≤ I.p) : 257 < I.h := by
  have := I.low_l hp
  unfold h r
  omega

theorem out_eq : I.out = I.l + 4*u + 4*2^k + 1 := by unfold out j h r; omega

theorem desc_frame {m z : Memory} (hm : I.Desc m)
    (fr : ∀ a, 201 ≤ a → a ≤ 213 → z a = m a) : I.Desc z := by
  simp (disch := decide) only [Desc, B.desc, fr]
  exact hm

/-- A logarithmic allowance for both large words, independent of the array sizes. -/
def allowance := I.p.size + I.Q.size + 1
abbrev win := R.window u n I.allowance

theorem word_fit : I.p + I.Q < 2^I.allowance := by
  have a : I.p < 2^(I.p.size+I.Q.size) := Nat.size_le.mp (Nat.le_add_right ..)
  have b : I.Q < 2^(I.p.size+I.Q.size) := Nat.size_le.mp (Nat.le_add_left ..)
  rw [allowance, pow_succ]
  omega

theorem address_fit (good : R.Good u k) :
    512 + I.out + 2*u*u + I.Q + n ≤ I.win.hi := by
  have hi := I.word_fit
  have hk := good.key_lt
  have c := good.buckets
  have hkn := Nat.mul_le_mul_right n hk.le
  have room := R.fill_room u n I.allowance
  change _ ≤ Width.ceiling u n I.allowance
  rw [out_eq, Nat.mul_assoc 2 u]
  unfold l xp ep ap Width.ceiling
  omega

theorem mid_le (good : R.Good u k) : I.j+2^k+2^k+u ≤ I.win.hi := by
  have := I.address_fit good
  unfold out at this
  omega

theorem wide : 16 + addressBits I.win.hi ≤ I.win.width := le_rfl

theorem payload_buffer (good : R.Good u k) (hp : 258 ≤ I.p) :
    LabelMaterial.Buffer I.win I.out (I.emitted*2) := by
  have := I.low_l hp
  have := I.out_eq
  have := I.address_fit good
  have := I.emitted_le
  rw [Nat.mul_assoc 2 u u] at *
  constructor <;> omega

end Batch

#print axioms Batch.Loaded
#print axioms Batch.Answer
#print axioms Batch.address_fit
#print axioms Batch.payload_buffer

end CVPRelease.FlexBucket
