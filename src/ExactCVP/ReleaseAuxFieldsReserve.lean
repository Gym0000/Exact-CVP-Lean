import ExactCVP.ReleaseAuxFieldsActive

/-!
# Binary lengths of the two actual per-tree reservations

In the nonempty case the last two inputs of the allocation formula are
the local cut and the mark reader's count. In the empty case there are
still routing records, with zero mark bits. We bound products using the
sum of the operand widths, without charging the value of a slot count.
-/

namespace CVPRelease.AuxFields

open AuxEntry (Job Valid)
open AuxSeal (args child step)
open ForestLoop (Batch)
open ScalarBounds (size_mul)
open CVP.Parameters (Cost HasRate)
open LinkRate (rank_rate const_rate scale_rate)

variable {m n d w b l j : ℕ}

/-- Includes both the full raw row counter and the number of routing levels. -/
def batchBits (n : ℕ) := 10*n+11 + SpineBudget.levelLimit n

def reserveBits (n b : ℕ) := 20*(batchBits n + b) + 48

theorem batchBits_rate : HasRate (fun n _ => batchBits n) 0 :=
  ((scale_rate 10 rank_rate).add (const_rate 11)).add SpineBudget.levelLimit_rate

theorem reserveBits_rate {B : Cost} (hb : HasRate B 0) :
    HasRate (fun n L => reserveBits n (B n L)) 0 :=
  (scale_rate 20 (batchBits_rate.add hb)).add (const_rate 48)

private theorem add_bits {a b p q : ℕ} (ha : a.size ≤ p) (hb : b.size ≤ q) :
    (a+b).size ≤ p+q+1 :=
  (TrimRAM.size_sum ..).trans (Nat.succ_le_succ (Nat.add_le_add ha hb))

theorem stride_bits (hj : j+1 ≤ w) :
    (TreeEdge.stride j).size ≤ 3*w+1 := by
  have group : Front.groupBits j + 1 ≤ 2*w+1 := by unfold Front.groupBits; omega
  exact (size_mul ((Setup.size_self _).trans hj) ((Setup.size_self _).trans group)).trans
    (by omega)

theorem cell_bits (hl : l ≤ w) (hj : j+1 ≤ w) :
    (TreeAppend.cellRate l j).size ≤ 8*w+24 := by
  have fst := add_bits (add_bits ((Setup.size_self _).trans hl) (stride_bits hj))
    (Setup.size_self 2)
  have times := size_mul ((Setup.size_self _).trans hj) ((Setup.size_self _).trans hl)
  have tail := Setup.size_self (l+4)
  have double := size_mul (Setup.size_self 2) (Setup.size_self (l+10))
  exact (add_bits (add_bits (add_bits fst double) times) tail).trans
    (by omega)

variable {t : Batch}

/-- The zero-child arm still reserves a path for every arrival. -/
theorem vacant_bits (blank : t.d = 0) (rank : t.n ≤ w) (levels : t.j+1 ≤ w)
    (arrivals : t.k.size ≤ w) (quota : t.cap.size ≤ w) :
    (VacantForest.reserve t).size ≤ 20*w+48 := by
  have zero : 2*(15*t.d*t.r) = 0 := by rw [blank]; simp
  have dim := (Setup.size_self _).trans rank
  have pre := add_bits (add_bits (size_mul dim dim) dim) (size_mul arrivals dim)
  have route : Front.recordBits 0 (Front.groupBits t.j) t.j = TreeEdge.stride t.j := by
    rw [Front.recordBits_eq, Nat.zero_add, TreeEdge.stride]
  have rows := size_mul (stride_bits levels) arrivals
  have paths := add_bits (add_bits (add_bits pre rows) arrivals) arrivals
  have band := size_mul ((Setup.size_self _).trans levels) dim
  have work := size_mul (size_mul (Setup.size_self 2) arrivals) (Setup.size_self (t.n+10))
  have out := size_mul quota (Setup.size_self (t.n+4))
  rw [VacantForest.reserve, zero, Nat.zero_add, route]
  exact (add_bits (add_bits (add_bits paths band) work) out).trans (by omega)

/-- The cut comes from the reader's own dependent type. In particular the
space for the chart is charged at the batch dimension, even when the child
table has stride zero. -/
theorem fresh_bits {c : ℕ} (q : EndLeaf.Request t.d t.r m c)
    (blank : t.d = 0) (rank : t.n ≤ w) (levels : t.j+1 ≤ w)
    (arrivals : t.k.size ≤ w) (quota : t.cap.size ≤ w) (tape : q.reader.count.size ≤ w) :
    (FreshForest.reserve t q).size ≤ 20*w+48 := by
  have zero : 2*(15*t.d*t.r) = 0 := by rw [blank]; simp
  have dim := (Setup.size_self _).trans rank
  have cut := (Setup.size_self _).trans (q.hk.trans rank)
  have chart := size_mul cut (Setup.size_self (2+2*t.n))
  have pre := add_bits (add_bits (size_mul dim dim) dim) chart
  have base := add_bits (add_bits pre tape) dim
  have count := add_bits (add_bits arrivals quota) (Setup.size_self 1)
  rw [FreshForest.reserve, zero, Nat.zero_add]
  exact (add_bits base (size_mul count (cell_bits rank levels))).trans (by omega)

section Job

variable {a : Job m n} {ok : Valid a}

/-- The only tape parameter for the nonempty arm, in binary. -/
def Tape (ok : Valid a) (b : ℕ) : Prop :=
  ∀ ne : 0 < (child ok).length,
    (FreshForest.reader (args ok) a.basis a.point a.cur.variance (child ok) ne).reader.count.size ≤ b

theorem levels (e : SpineBudget.Emission n d a.parent a.cur (args ok)) :
    (args ok).j+1 ≤ SpineBudget.levelLimit n := by
  have log := SpineBudget.logarithm_le n
  have idx := e.index.2.trans (Nat.pow_le_pow_left log _)
  have len := Nat.mul_le_mul (Nat.mul_le_mul_left 24 log) idx
  rw [Nat.mul_assoc 24 (2*n), ← pow_succ'] at len
  rw [e.levels]
  exact len.trans (Nat.le_succ _)

/-- The true rank, repetitions, capacity, arrivals, and number of slots
come from the same decoded emission, at the post-publication address. -/
theorem counters (e : SpineBudget.Emission n d a.parent a.cur (args ok)) :
    let t := Batch.fromArgs (args ok)
    t.n = a.cur.cols ∧ t.n ≤ SpineBudget.residual n d ∧
    (args ok).reps.size ≤ 10*n+11 ∧ (args ok).slots.size ≤ 10*n+11 ∧
    t.k.size ≤ 10*n+11 ∧ t.cap.size ≤ 10*n+11 := by
  intro t
  have rank : t.n = a.cur.cols := Batch.rank _ e.valid
  have slots := (Nat.size_le_size e.slots_le).trans (RisePrice.rowLimit_size n d)
  have rep : (args ok).reps ≤ (args ok).slots :=
    Nat.le_mul_of_pos_right _ (args ok).cap_pos
  have cap : (args ok).cap ≤ (args ok).slots :=
    Nat.le_mul_of_pos_left _ (args ok).reps_pos
  have arrivals : t.k = (args ok).cap := e.arrivals.trans e.cap.symm
  have bound := (Nat.size_le_size cap).trans slots
  exact ⟨rank, rank.trans_le e.saved, (Nat.size_le_size rep).trans slots,
    slots, (congrArg Nat.size arrivals).trans_le bound, bound⟩

theorem reserve (e : SpineBudget.Emission n d a.parent a.cur (args ok)) (tape : Tape ok b) :
    (step ok).size ≤ reserveBits n b := by
  let t := Batch.fromArgs (args ok)
  obtain ⟨_,small,_,_,hk,hc⟩ := counters e
  have rank : t.n ≤ n := small.trans (Nat.sub_le ..)
  have level : t.j+1 ≤ SpineBudget.levelLimit n := levels e
  let w := batchBits n + b
  have nums : 10*n+11 ≤ w := by unfold w batchBits; omega
  have hn : t.n ≤ w := rank.trans (by omega)
  have hj : t.j+1 ≤ w := level.trans (by unfold w batchBits; omega)
  unfold AuxSeal.step ForestSwitch.step
  dsimp only
  split
  · rename_i ne
    exact fresh_bits (t := t) _ rfl hn hj (hk.trans nums) (hc.trans nums)
      ((tape ne).trans (Nat.le_add_left ..))
  · exact vacant_bits (t := t) rfl hn hj (hk.trans nums) (hc.trans nums)

end Job

#print axioms add_bits
#print axioms batchBits
#print axioms reserveBits
#print axioms batchBits_rate
#print axioms reserveBits_rate
#print axioms stride_bits
#print axioms cell_bits
#print axioms vacant_bits
#print axioms fresh_bits
#print axioms levels
#print axioms counters
#print axioms reserve

end CVPRelease.AuxFields
