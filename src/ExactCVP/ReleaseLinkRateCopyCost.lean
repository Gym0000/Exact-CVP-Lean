import ExactCVP.ReleaseLinkRateCopyLoop
import ExactCVP.ReleaseLinkRateSum

/-!
# Charging journaled copies at their original rate

For arbitrary payloads the sum of word widths is carried as a summand.
For a tagged input the only long word is the length header. Both the
instructions that prepare the stores and the final failed branch are paid.
-/

namespace CVPRelease.LinkRate

open CVP.Parameters LinftySVP.Algorithm Guest

variable {r b p : ℝ} {B pc len T : Cost}

/-- Exact journal writer costs over arbitrary destinations and payloads.
Widths of the values and logical destinations are summed, with repetitions. -/
theorem writer_sum_le (B count : ℕ) (addr : ℕ → ℕ) (word : ℕ → ℤ) :
    (∑ i ∈ Finset.range count, Log.charge B i (addr i) (word i)) ≤
      count * (141 + 5 * addressBits B + 6 * addressBits count) +
        ∑ i ∈ Finset.range count, (2 * addressBits (addr i) + bits (word i)) := by
  calc
    _ ≤ ∑ i ∈ Finset.range count, (141 + 5 * addressBits B + 6 * addressBits count +
          (2 * addressBits (addr i) + bits (word i))) := by
      refine Finset.sum_le_sum fun i hi => (Log.charge_le ..).trans ?_
      have h : addressBits i ≤ addressBits count := Nat.size_le_size (Finset.mem_range.mp hi).le
      unfold Log.budget
      omega
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem writer_sum_rate (addr : ℕ → ℕ → ℕ → ℕ) (word : ℕ → ℕ → ℕ → ℤ)
    (hb : HasRate B b) (hl : HasRate len r)
    (hw : HasRate (fun n L => ∑ i ∈ Finset.range (len n L),
      (2 * addressBits (addr n L i) + bits (word n L i))) r) :
    HasRate (fun n L => ∑ i ∈ Finset.range (len n L),
      Log.charge (B n L) i (addr n L i) (word n L i)) r :=
  ((mul_zero_rate hl (((const_rate 141).add (scale_rate 5 (addressBits_rate hb))).add
    (scale_rate 6 (addressBits_rate hl)))).add hw).mono (fun _ _ => writer_sum_le ..)

theorem tag_width (x : List Bool) {i : ℕ} (hi : i ≤ x.length) :
    bits (loadBits x i) ≤ addressBits x.length + 2 := by
  cases i with
  | zero =>
    rw [loadBits_header, Address.cast_bits]
    exact Nat.le_add_right ..
  | succ i =>
    rw [Nat.add_comm i, loadBits_bit x ⟨i, hi⟩]
    split
    · exact (show bits (2:ℤ) = 2 from rfl).le.trans (Nat.le_add_left ..)
    · exact (show bits (1:ℤ) = 1 from rfl).le.trans (by omega)

/-- Uniform price when the source lies below the guest bank. -/
def copyBound (B pc len : ℕ) : ℕ :=
  (len+1) * (300 * Clear.scale B (len+1) pc)

theorem roundFee_le (B src pc : ℕ) (x : List Bool) {i k : ℕ}
    (hs : src ≤ B) (hi : i ≤ x.length) (hk : k ≤ x.length) :
    roundFee B src pc i k (loadBits x i) ≤ 300 * Clear.scale B (x.length+1) pc := by
  have v := tag_width x hi
  have pay := Log.charge_le B i i (loadBits x i)
  have addr := Clear.bits_add_le src i
  have double := Log.double_bits_le i
  have srcBits : addressBits src ≤ addressBits B := Nat.size_le_size hs
  have idx : addressBits i ≤ addressBits x.length := Nat.size_le_size hi
  have count : addressBits k ≤ addressBits x.length := Nat.size_le_size hk
  have before : addressBits (k+1) ≤ addressBits (x.length+1) :=
    Nat.size_le_size (Nat.succ_le_succ hk)
  have size : addressBits x.length ≤ addressBits (x.length+1) := Nat.size_le_size (Nat.le_succ _)
  unfold roundFee copyCost prepCost Clear.scale
  unfold Log.budget at pay
  omega

theorem copyBill_le (B src pc : ℕ) (x : List Bool) (hs : src ≤ B) :
    copyBill B src pc (loadBits x) 0 (x.length+1) ≤ copyBound B pc x.length := by
  unfold copyBill copyBound
  calc
    _ ≤ ∑ _i ∈ Finset.range (x.length+1), 300 * Clear.scale B (x.length+1) pc := by
      apply Finset.sum_le_sum
      intro i hi
      have := Finset.mem_range.mp hi
      exact roundFee_le _ _ _ _ hs (by omega) (by omega)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem copyTicks_le (B pc len : ℕ) : 12*(len+1) ≤ copyBound B pc len := by
  rw [Nat.mul_comm, copyBound]
  exact Nat.mul_le_mul_left _ (by unfold Clear.scale; omega)

theorem copyBound_rate (hr : 0 ≤ r) (hb : HasRate B b) (hp : HasRate pc p)
    (hl : HasRate len r) :
    HasRate (fun n L => copyBound (B n L) (pc n L) (len n L)) r :=
  mul_zero_rate (succ_rate hr hl) (scale_rate 300
    (((constant_one.add (addressBits_rate hb)).add (addressBits_rate (succ_rate hr hl))).add
      (addressBits_rate hp)))

/-- Exact copy price, allowing different words at every pair of sizes. -/
theorem copyBill_rate (hr : 0 ≤ r) (hb : HasRate B b) (hp : HasRate pc p)
    (src : Cost) (hs : ∀ n L, src n L ≤ B n L) (x : ℕ → ℕ → List Bool)
    (hl : HasRate (fun n L => (x n L).length) r) :
    HasRate (fun n L => copyBill (B n L) (src n L) (pc n L)
      (loadBits (x n L)) 0 ((x n L).length+1)) r :=
  (copyBound_rate hr hb hp hl).mono fun n L => copyBill_le _ _ _ _ (hs n L)

/-- The exact six-instruction writer subcharges of a tagged copy. -/
theorem input_writer_rate (hr : 0 ≤ r) (hb : HasRate B b) (x : ℕ → ℕ → List Bool)
    (hl : HasRate (fun n L => (x n L).length) r) :
    HasRate (fun n L => ∑ j ∈ Finset.range ((x n L).length + 1),
      Log.charge (B n L) j j (loadBits (x n L) j)) r := by
  refine (copyBill_rate hr hb (const_rate 0) (fun _ _ => 0)
    (fun _ _ => Nat.zero_le _) x hl).mono fun n L => ?_
  unfold copyBill
  apply Finset.sum_le_sum
  intro j _
  rw [Nat.zero_add, roundFee, copyCost]
  exact (Nat.le_add_left ..).trans (Nat.le_add_right ..)

/-- Copy, invoke and return through cleanup. Only the PC changes between
the copy loop and the compiled guest. -/
def totalFee (B pc size len T : ℕ) : ℕ :=
  copyBound B pc len + callFee B (pc+12) size len T

theorem totalFee_rate (hr : 0 ≤ r) (hb : HasRate B b) (hp : HasRate pc p)
    (hl : HasRate len r) (ht : HasRate T r) (G : Program) :
    HasRate (fun n L => totalFee (B n L) (pc n L) G.length (len n L) (T n L)) r :=
  (copyBound_rate hr hb hp hl).add (callFee_rate hr hb
    ((hp.raise (le_max_left p 0)).add ((const_rate 12).raise (le_max_right ..))) hl ht G)

end CVPRelease.LinkRate
