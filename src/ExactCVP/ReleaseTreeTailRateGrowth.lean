import ExactCVP.ReleaseTreeTailRateWidth

/-!
# Growth and widths in the repeated forest

The initial concatenation array and every subsequent reservation are
counted once. The numerical advance is independent of the old frontier.
Its binary length is linear in the scalar bound even at zero repetitions.
-/

namespace CVPRelease.TreeTailRate

open ForestLoop (Batch)
open EndLeaf (Request)
open FreshForest (reserve args Ports job tables)
open CVP.BinaryFiber (Maps)

variable {D c b : ℕ} {t : Batch} {q : Request t.d t.r D c}

/-- Only the row dimension, depth and number of tape cells are needed to
price a reservation. The cut bound is part of the request itself. -/
structure Shape (t : Batch) (q : Request t.d t.r D c) (b : ℕ) : Prop where
  dim : t.n ≤ b
  depth : t.j ≤ b
  tape : q.reader.count ≤ b

/-- The counts and old frontier enter the scalar estimates only in bits. -/
structure BatchInputs (t : Batch) (q : Request t.d t.r D c) (b : ℕ) : Prop
    extends Shape t q b where
  arrivals : t.k.size ≤ b
  quota : t.cap.size ≤ b
  reps : t.count.size ≤ b
  base : t.base.size ≤ b

/-- Common cost in cells for the two copies of the rectangular map,
the square, diagonal, chart, random tape and temporary vector. -/
def headCells (b : ℕ) := 5 * Nat.pow b 2 + 5*b

def reserveUnit (b : ℕ) := headCells b + cells b

/-- Includes the ordered output array as well as the per-invocation cells. -/
def arenaUnit (b : ℕ) := b + reserveUnit b

/-- Number of arrival, quota and fixed overhead units over all trees. -/
def volume (count k cap : ℕ) := count * (k+cap+1)

def advance (count k cap b : ℕ) := volume count k cap * arenaUnit b

theorem headCells_le (h : Shape t q b) :
    2*(15*t.d*t.r) + t.n*t.n + t.n + c*(2+2*t.n) + q.reader.count + t.n ≤ headCells b := by
  have n := h.dim
  have d : 15*t.d ≤ b := (Nat.le_add_right ..).trans n
  have r : t.r ≤ b := (Nat.le_add_left ..).trans n
  have k : c ≤ b := q.hk.trans n
  have v := h.tape
  calc
    _ ≤ 2*(b*b) + b*b + b + b*(2+2*b) + b + b := by gcongr
    _ = headCells b := by rw [headCells, Nat.pow_eq]; ring

theorem reserve_le (h : Shape t q b) :
    reserve t q ≤ (t.k+t.cap+1)*reserveUnit b := by
  rw [reserveUnit, Nat.mul_add]
  exact Nat.add_le_add ((headCells_le h).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    (Nat.mul_le_mul_left _ (cellRate_le h.dim h.depth))

theorem last_le (h : Shape t q b) :
    t.last (reserve t q) ≤ t.base + advance t.count t.k t.cap b := by
  rw [Batch.last, Batch.start, Batch.slots, Nat.add_assoc, advance, volume, arenaUnit,
    Nat.mul_add _ b (reserveUnit b), Nat.mul_assoc t.count (t.k+t.cap+1) (reserveUnit b)]
  exact Nat.add_le_add_left (Nat.add_le_add
    (Nat.mul_le_mul (Nat.mul_le_mul_left t.count (by omega)) h.dim)
    (Nat.mul_le_mul_left t.count (reserve_le h))) _

theorem last_sub_le (h : Shape t q b) :
    t.last (reserve t q) - t.base ≤ advance t.count t.k t.cap b := by
  have := last_le h
  omega

theorem arenaUnit_eq (b : ℕ) : arenaUnit b = 8*(b*b) + 16*b + 29 := by
  unfold arenaUnit reserveUnit headCells cells
  rw [Nat.pow_eq]
  ring

theorem arenaUnit_bits (b : ℕ) : (arenaUnit b).size ≤ 2*b+7 := by
  have self := Setup.size_self b
  have square := ScalarBounds.size_mul (show (8:ℕ).size ≤ 4 by decide)
    (ScalarBounds.size_mul self self)
  have linear := ScalarBounds.size_mul (show (16:ℕ).size ≤ 5 by decide) self
  have sum : (8*(b*b) + 16*b).size ≤ 2*b+5+1 :=
    ScalarBounds.size_add (square.trans (by omega)) (linear.trans (by omega))
  rw [arenaUnit_eq]
  exact ScalarBounds.size_add sum ((show (29:ℕ).size ≤ 5 by decide).trans (by omega))

theorem volume_bits {count k cap : ℕ} (hc : count.size ≤ b)
    (hk : k.size ≤ b) (hq : cap.size ≤ b) : (volume count k cap).size ≤ 2*b+2 :=
  (ScalarBounds.size_mul hc (count_bits hk hq)).trans (by omega)

theorem advance_bits {count k cap : ℕ} (hc : count.size ≤ b)
    (hk : k.size ≤ b) (hq : cap.size ≤ b) : (advance count k cap b).size ≤ 4*b+9 :=
  (ScalarBounds.size_mul (volume_bits hc hk hq) (arenaUnit_bits b)).trans (by omega)

theorem reserve_bits (h : BatchInputs t q b) : (reserve t q).size ≤ 3*b+9 := by
  have step : (reserveUnit b).size ≤ 2*b+7 :=
    (Nat.size_le_size (Nat.le_add_left (reserveUnit b) b)).trans (arenaUnit_bits b)
  exact (Nat.size_le_size (reserve_le h.toShape)).trans
    ((ScalarBounds.size_mul (count_bits h.arrivals h.quota) step).trans (by omega))

theorem last_bits (h : BatchInputs t q b) : (t.last (reserve t q)).size ≤ 4*b+10 :=
  (Nat.size_le_size (last_le h.toShape)).trans
    (ScalarBounds.size_add (h.base.trans (by omega)) (advance_bits h.reps h.arrivals h.quota))

/-- This is the full box in the three finite maxima. In particular the
frontier has no lower bound and the two counters need not be consistent. -/
def InBox (t : Batch) (q : Request t.d t.r D c) (f used left : ℕ) : Prop :=
  f ≤ t.last (reserve t q) ∧ used ≤ t.slots ∧ left ≤ t.count

variable {f used left pc : ℕ} {p : Ports} {mode : Bool}

theorem cursor_bits (h : BatchInputs t q b) (box : InBox t q f used left) :
    f.size ≤ 4*b+10 ∧ used.size ≤ 2*b ∧ left.size ≤ b :=
  ⟨(Nat.size_le_size box.1).trans (last_bits h),
    (Nat.size_le_size box.2.1).trans ((ScalarBounds.size_mul h.reps h.quota).trans (by omega)),
    (Nat.size_le_size box.2.2).trans h.reps⟩

/-- The full high end of the post-head tree fits in one reservation, even
for indices that never arise during an execution. -/
theorem ceiling_le (mode : Bool) (t : Batch) (q : Request t.d t.r D c)
    (p : Ports) (pc f used left : ℕ) (M : Maps (15*t.d) t.r) :
    let a := args t p f used left
    TreeEdge.ceiling (job mode t a q pc M) (FreshForest.edge t a) ≤ f + reserve t q := by
  intro a
  have room := (FreshForest.free_bounds mode t a c).2
  rw [MatrixDraw.Params.next_eq] at room
  change (tables mode t a c).free ≤ f + 2*(15*t.d*t.r) + t.n*t.n + t.n + c*(2+2*t.n) at room
  rw [TreeAppend.ceiling_eq, FreshForest.dest_eq]
  have grow := TreeAppend.growth_le (job mode t a q pc M) (FreshForest.edge t a)
  change _ ≤ (t.k+t.cap+1)*TreeAppend.cellRate t.n t.j at grow
  unfold reserve
  omega

/-- These inequalities use just the order of the allocator's expressions.
They need neither a live entry nor a relationship between the old tables and f. -/
theorem job_order (mode : Bool) (t : Batch) (a : TreeHead.Args) (q : Request t.d t.r D c)
    (pc : ℕ) (M : Maps (15*t.d) t.r) :
    let J := job mode t a q pc M
    (FreshForest.edge t a).mat ≤ J.dst ∧ J.p ≤ J.dst ∧ J.dst ≤ J.stop ∧
      J.stop ≤ TreeEdge.ceiling J (FreshForest.edge t a) := by
  intro J
  have room := (FreshForest.free_bounds mode t a c).1
  have endAt : (a.draw t.d t.r).next ≤ J.dst :=
    room.trans (by rw [show J.dst = _ from FreshForest.dest_eq mode t a q pc M]; omega)
  have raw : (a.draw t.d t.r).raw ≤ J.dst := (Nat.le_add_right ..).trans endAt
  have square : (a.draw t.d t.r).square ≤ (a.draw t.d t.r).raw := by
    unfold MatrixDraw.Params.raw MatrixDraw.Params.diag
    omega
  have mat : J.p = (a.draw t.d t.r).square := by
    cases mode <;> rfl
  refine ⟨raw, mat.le.trans (square.trans raw), Nat.le_add_right .., ?_⟩
  unfold TreeEdge.ceiling TreeEdge.peelBase TreeEdge.pathBase
  omega

/-- Bounds passed to an independent leaf estimate at the real entry PC.
The job can start at the very last index of the maximum, so one more
reservation is included here. -/
theorem job_bits {w : ℕ} (h : BatchInputs t q b) (box : InBox t q f used left)
    (hp : pc.size ≤ w) (mode : Bool) (p : Ports) (M : Maps (15*t.d) t.r) :
    let a := args t p f used left
    let J := job mode t a q pc M
    J.pc.size ≤ w+12 ∧ J.p.size ≤ 4*b+11 ∧ J.dst.size ≤ 4*b+11 ∧
    J.stop.size ≤ 4*b+11 ∧ (FreshForest.edge t a).mat.size ≤ 4*b+11 := by
  intro a J
  have ceil := (Nat.size_le_size (ceiling_le mode t q p pc f used left M)).trans
    (ScalarBounds.size_add (cursor_bits h box).1 ((reserve_bits h).trans (by omega)))
  obtain ⟨raw,mat,dst,stop⟩ := job_order mode t a q pc M
  have hs := (Nat.size_le_size stop).trans ceil
  have hd := (Nat.size_le_size dst).trans hs
  refine ⟨?_, (Nat.size_le_size mat).trans hd, hd, hs, (Nat.size_le_size raw).trans hd⟩
  change (pc + FreshForest.offset mode + 35).size ≤ _
  rw [Nat.add_assoc]
  exact offset_bits hp (by cases mode <;> decide)

#print axioms headCells
#print axioms arenaUnit
#print axioms volume
#print axioms advance
#print axioms reserveUnit
#print axioms last_le
#print axioms last_sub_le
#print axioms advance_bits
#print axioms cursor_bits
#print axioms job_bits

end CVPRelease.TreeTailRate
