import ExactCVP.ReleaseFinishRateRates

/-!
# Many returns with arbitrary changes of dimensions and input arrays

The bound on the sum uses the sum of the actual multiplicities. This
same sum controls the number of calls and all three counters, so it also
pays for their binary lengths and the binary length of the total growth.
-/
namespace CVPRelease.FinishRate

open CVP.Parameters (Cost HasRate)
open LinkRate (const_rate succ_rate sum_overhead_rate)
open Finset (range)

def Call.weight (c : Call) := count c.R c.K c.p.cap

/-- Uniform inputs other than the cursor and the three counters.
The caller need not bound either the correction or the selection workspace. -/
structure Payload (c : Call) (x : ℕ) : Prop where
  rows : c.m ≤ x
  cols : c.n ≤ x
  wire : (Spec.cvpBits c.A c.t).length ≤ x
  roots : rowWidth c.raw ≤ x
  moves : rowWidth c.us ≤ x
  a : c.a.size ≤ x
  d : c.d.size ≤ x
  b : c.b.natAbs.size ≤ x
  q : c.q.natAbs.size ≤ x
  pc : c.pc.size ≤ x

/-- Total multiplicity of a finite prefix. -/
def total (s : ℕ → Call) : ℕ → ℕ
  | 0 => 0
  | N+1 => total s N + (s N).weight

theorem total_eq (s : ℕ → Call) (N : ℕ) : total s N = ∑ i ∈ range N, (s i).weight := by
  induction N with
  | zero => simp [total]
  | succ N ih => rw [total, Finset.sum_range_succ, ih]

/-- A gap allowance permits other allocations between returns. Taking
gap = 0 and F (i+1) = (s i).endAt gives exact cursor threading. -/
structure Batch (s : ℕ → Call) (F : ℕ → ℕ) (N x gap : ℕ) : Prop where
  data : ∀ i < N, Payload (s i) x
  base : ∀ i < N, (s i).p.free ≤ F i
  next : ∀ i < N, F (i+1) ≤ (s i).endAt + gap

variable {s : ℕ → Call} {F : ℕ → ℕ} {N x gap i j : ℕ}

theorem Call.counters (c : Call) :
    c.R+1 ≤ c.weight ∧ c.K+1 ≤ c.weight ∧ c.p.cap+1 ≤ c.weight := by
  exact ⟨(Nat.le_mul_of_pos_right _ (Nat.succ_pos c.K)).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos c.R)).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))⟩

theorem length_le_total (s : ℕ → Call) (N : ℕ) : N ≤ total s N := by
  rw [total_eq]
  calc
    N = ∑ _i ∈ range N, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => (Nat.succ_le_succ (Nat.zero_le _)).trans
      (s i).counters.1

theorem counters_le_total (s : ℕ → Call) (h : i < N) :
    (s i).R ≤ total s N ∧ (s i).K ≤ total s N ∧ (s i).p.cap ≤ total s N := by
  have le : (s i).weight ≤ total s N := by
    rw [total_eq]
    exact Finset.single_le_sum (f := fun j => (s j).weight) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr h)
  have := (s i).counters
  omega

/-- Width argument for one common polynomial. f, g and t are respectively
the bit lengths of the *initial* cursor, gap allowance and total weight. -/
def batchBits (x f g t : ℕ) := x + f + g + t + cellBits x x t t + 2

namespace Batch

variable (h : Batch s F N x gap)
include h

theorem end_le (hi : i < N) :
    (s i).endAt ≤ F i + cells x x (total s N) (total s N) (total s N) :=
  (s i).end_le.trans (Nat.add_le_add (h.base i hi)
    (cells_mono (h.data i hi).rows (h.data i hi).cols (counters_le_total s hi).1
      (counters_le_total s hi).2.1 (counters_le_total s hi).1))

theorem step (i : ℕ) (hi : i < N) :
    F (i+1) ≤ F i + (cells x x (total s N) (total s N) (total s N) + gap) := by
  rw [← Nat.add_assoc]
  exact (h.next i hi).trans (Nat.add_le_add_right (h.end_le hi) _)

/-- The old cursor occurs with coefficient one, even after N calls. -/
theorem cursor (hj : j ≤ N) :
    F j ≤ F 0 + j * (cells x x (total s N) (total s N) (total s N) + gap) :=
  accumulate h.step hj

theorem cursor_bits (hj : j ≤ N) :
    (F j).size ≤ batchBits x (F 0).size gap.size (total s N).size := by
  have le := accumulate_size h.step hj
  have hN := Nat.size_le_size (length_le_total s N)
  have hc := cells_size x x (total s N) (total s N) le_rfl
  have := size_add (cells x x (total s N) (total s N) (total s N)) gap
  unfold batchBits
  omega

theorem small (hi : i < N) :
    let c := s i
    Small c.p c.A c.t c.us c.raw c.a c.d c.b c.q c.pc
      (batchBits x (F 0).size gap.size (total s N).size) := by
  intro c
  have E : x ≤ batchBits x (F 0).size gap.size (total s N).size := by unfold batchBits; omega
  have T : (total s N).size ≤ batchBits x (F 0).size gap.size (total s N).size := by
    unfold batchBits
    omega
  have p := h.data i hi
  obtain ⟨r,k,a⟩ := counters_le_total s hi
  exact ⟨p.rows.trans E, p.cols.trans E, p.wire.trans E,
    (inputWidth_eq c.raw c.us).trans_le ((max_le p.roots p.moves).trans E),
    (Nat.size_le_size r).trans T, (Nat.size_le_size k).trans T,
    (Nat.size_le_size (h.base i hi)).trans (h.cursor_bits hi.le),
    (Nat.size_le_size a).trans T, p.a.trans E, p.d.trans E, p.b.trans E,
    p.q.trans E, p.pc.trans E⟩

theorem price (hi : i < N) :
    (s i).price ≤ (s i).weight * unit (batchBits x (F 0).size gap.size (total s N).size) :=
  (h.small hi).price

theorem sum_price :
    (∑ i ∈ range N, (s i).price) ≤
      total s N * unit (batchBits x (F 0).size gap.size (total s N).size) := by
  generalize eq : batchBits x (F 0).size gap.size (total s N).size = w
  rw [total_eq, Finset.sum_mul]
  subst w
  exact Finset.sum_le_sum fun _ hi => h.price (Finset.mem_range.mp hi)

/-- A returned endpoint is covered even if the caller resets its next
cursor to a smaller value. -/
theorem endpoint_bits (hi : i < N) :
    (s i).endAt.size ≤ batchBits x (F 0).size gap.size (total s N).size := by
  let D := cells x x (total s N) (total s N) (total s N)
  have num : (s i).endAt ≤ F 0 + N*(D+gap) := by
    calc
      _ ≤ F i + D := h.end_le hi
      _ ≤ F 0 + i*(D+gap) + (D+gap) := Nat.add_le_add (h.cursor hi.le) (Nat.le_add_right ..)
      _ = F 0 + (i+1)*(D+gap) := by rw [Nat.succ_mul, Nat.add_assoc]
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
  have hN := Nat.size_le_size (length_le_total s N)
  have hc : D.size ≤ _ := cells_size x x (total s N) (total s N) le_rfl
  have := size_add D gap
  have := size_mul N (D+gap)
  refine (Nat.size_le_size num).trans ((size_add ..).trans ?_)
  unfold batchBits
  omega

end Batch

theorem batchBits_rate {X f g t : Cost} (hx : HasRate X 0) (hf : HasRate f 0)
    (hg : HasRate g 0) (ht : HasRate t 0) :
    HasRate (fun n L => batchBits (X n L) (f n L) (g n L) (t n L)) 0 :=
  ((((hx.add hf).add hg).add ht).add (cellBits_rate hx hx ht ht)).add (const_rate 2)

/-- Joint result for a varying number of heterogeneous calls. Only the
total multiplicity is charged at rate ρ. All prefixes and returned endpoints
share one rate-zero bit budget, even for exponentially many calls. -/
theorem batch_rate {S : ℕ → ℕ → ℕ → Call} {P : ℕ → ℕ → ℕ → ℕ} {J X G : Cost} {ρ : ℝ}
    (run : ∀ n L, Batch (S n L) (P n L) (J n L) (X n L) (G n L))
    (hx : HasRate X 0) (hf : HasRate (fun n L => (P n L 0).size) 0)
    (hg : HasRate (fun n L => (G n L).size) 0)
    (ht : HasRate (fun n L => total (S n L) (J n L)) ρ) :
    HasRate (fun n L => ∑ i ∈ range (J n L), (S n L i).price) ρ ∧
    HasRate (fun n L => (P n L (J n L)).size) 0 ∧
    ∃ W : Cost, HasRate W 0 ∧ ∀ n L,
      (∀ j ≤ J n L, (P n L j).size ≤ W n L) ∧
      ∀ i < J n L, (S n L i).endAt.size ≤ W n L ∧
        (S n L i).price ≤ (S n L i).weight * unit (W n L) := by
  have hw := batchBits_rate hx hf hg (size_rate ht)
  have hs := ht
  simp only [total_eq] at hs
  refine ⟨sum_overhead_rate (fun n L => range (J n L)) (fun n L i => (S n L i).weight)
    (fun n L i => (S n L i).price) hs (unit_rate hw) ?_,
    hw.mono (fun n L => (run n L).cursor_bits le_rfl), _, hw, ?_⟩
  · exact fun n L _ hi => (run n L).price (Finset.mem_range.mp hi)
  · exact fun n L => ⟨fun _ hj => (run n L).cursor_bits hj, fun _ hi =>
      ⟨(run n L).endpoint_bits hi, (run n L).price hi⟩⟩

#print axioms Call.weight
#print axioms total
#print axioms batchBits
#print axioms Batch.cursor
#print axioms Batch.cursor_bits
#print axioms Batch.sum_price
#print axioms Batch.endpoint_bits
#print axioms batch_rate

end CVPRelease.FinishRate
