import ExactCVP.ReleaseTreeTailRateMax

/-!
# Charging the full forest

The initial arithmetic, test and back edge are charged at their installed
sites. The exit test and jump are paid even if the loop is never entered.
For an actual argument record the repetition count is positive, allowing
the one-time charge to be absorbed by the same linear volume.
-/

namespace CVPRelease.TreeTailRate

open ForestLoop (Batch donePC header skip fee finalFee)
open FreshForest (Ports code reserve bound)
open ForestArgs (Args)
open EndLeaf (Request)

variable {D c b H L pc : ℕ} {t : Batch} {q : Request t.d t.r D c} {p : Ports} {mode : Bool}

/-- Each guard or jump reads either the repetition count or the frontier. -/
def jump (b : ℕ) := 5*b+31

def setupCost (b : ℕ) := 139904 * Nat.pow (2*b) 3

/-- Only the tail is multiplied by the arrivals and quota in this estimate. -/
def visitCost (k cap b H L : ℕ) := 2*jump b + H + (k+cap+1)*poly (2*b+L)

def charge (count k cap b H L : ℕ) :=
  setupCost b + (count * visitCost k cap b H L + 2*jump b)

/-- A polynomial factor with independent allowances for the head and leaf. -/
def fullUnit (b H L : ℕ) := setupCost b + 2*jump b + H + poly (2*b+L)

theorem donePC_bits (mode : Bool) (hp : pc.size ≤ b) :
    (donePC (code mode) (pc+87)).size ≤ b+12 := by
  rw [← ForestLoop.program_length]
  change (pc + (FreshForest.program mode pc).length).size ≤ _
  rw [FreshForest.program_length]
  exact offset_bits hp (by cases mode <;> decide)

theorem header_le (h : BatchInputs t q b) (hp : pc.size ≤ b) :
    header t (pc+87) ≤ jump b := by
  have site : (pc+87+2).size ≤ b+12 := by
    rw [Nat.add_assoc]
    exact offset_bits hp (by decide)
  have := h.reps
  change 9 + (pc+87+2).size + t.count.size ≤ 5*b+31
  omega

theorem skip_le {dest : ℕ} (h : BatchInputs t q b) (hd : dest.size ≤ b+12) :
    skip t (reserve t q) dest ≤ jump b := by
  have := last_bits h
  change 9 + dest.size + (t.last (reserve t q)).size ≤ 5*b+31
  omega

theorem fee_le (h : BatchInputs t q b) (hp : pc.size ≤ b)
    (head : UniformHead mode t q p (pc+87+2) H L) :
    fee t (reserve t q) (bound mode t q p (pc+87+2)) (pc+87) ≤ visitCost t.k t.cap b H L := by
  have test := header_le h hp
  have back := skip_le h (offset_bits hp (show 87 ≤ 2047 by decide))
  have body := bound_le h head
  unfold fee visitCost
  omega

theorem finalFee_le (h : BatchInputs t q b) (hp : pc.size ≤ b) (mode : Bool) :
    finalFee t (reserve t q) (pc+87) (code mode) ≤ 2*jump b := by
  rw [two_mul]
  exact Nat.add_le_add (header_le h hp) (skip_le h (donePC_bits mode hp))

theorem loop_le (h : BatchInputs t q b) (hp : pc.size ≤ b)
    (head : UniformHead mode t q p (pc+87+2) H L) :
    ForestLoop.cost t (reserve t q) (bound mode t q p (pc+87+2)) (pc+87) (code mode) ≤
      t.count * visitCost t.k t.cap b H L + 2*jump b :=
  Nat.add_le_add (Nat.mul_le_mul_left t.count (fee_le h hp head)) (finalFee_le h hp mode)

theorem visitCost_le (k cap b H L : ℕ) :
    visitCost k cap b H L ≤ (k+cap+1)*fullUnit b H L := by
  rw [visitCost, fullUnit, Nat.mul_add (k+cap+1)]
  exact Nat.add_le_add_right ((show 2*jump b + H ≤ setupCost b + 2*jump b + H by omega).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) _

theorem charge_le (count k cap b H L : ℕ) :
    charge count k cap b H L ≤ (volume count k cap + 1)*fullUnit b H L := by
  have body := Nat.mul_le_mul_left count (visitCost_le k cap b H L)
  rw [← Nat.mul_assoc, ← volume] at body
  have fixed : setupCost b + 2*jump b ≤ fullUnit b H L := by unfold fullUnit; omega
  rw [charge, Nat.succ_mul (volume count k cap)]
  omega

variable {x : Args} {u : Request x.d x.tail D c}

theorem setup_le (hs : x.scale ≤ b) (hp : pc.size ≤ b) :
    ForestArgs.timeBudget x pc ≤ setupCost b := by
  have m : ForestArgs.meter x pc ≤ 2*b := by
    rw [ForestArgs.meter, ScalarBounds.bits_eq_size]
    omega
  exact (ForestArgs.cubic x pc).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left m 3))

/-- The sharper estimate separates setup, one head per tree, all the
arrival and quota charges, and the extra final pair of branches. -/
theorem cost_le_charge (h : BatchInputs (Batch.fromArgs x) u b)
    (hs : x.scale ≤ b) (hp : pc.size ≤ b)
    (head : UniformHead mode (Batch.fromArgs x) u p (pc+87+2) H L) :
    FreshForest.cost mode x p u pc ≤ charge x.reps x.arrivals x.cap b H L :=
  Nat.add_le_add (setup_le hs hp) (loop_le h hp head)

theorem cost_le_fullUnit (h : BatchInputs (Batch.fromArgs x) u b)
    (hs : x.scale ≤ b) (hp : pc.size ≤ b)
    (head : UniformHead mode (Batch.fromArgs x) u p (pc+87+2) H L) :
    FreshForest.cost mode x p u pc ≤
      (volume x.reps x.arrivals x.cap + 1)*fullUnit b H L :=
  (cost_le_charge h hs hp head).trans (charge_le ..)

/-- The original eight argument words, the placement and the tape length.
No computed schedule parameter needs to be estimated by the caller. -/
structure Inputs (x : Args) (u : Request x.d x.tail D c) (pc b : ℕ) : Prop where
  original : x.n ≤ b
  rank : x.l ≤ b
  split : x.d ≤ b
  quota : x.a ≤ b
  index : x.i ≤ b
  confidence : x.b ≤ b
  base : x.f.size ≤ b
  site : pc.size ≤ b
  tape : u.reader.count ≤ b

/-- All schedule bit lengths and the numerical routing depth fit here. -/
def inputCap (b : ℕ) := 19*(40+8*b) + 48*Nat.pow b 2

theorem le_inputCap (b : ℕ) : b ≤ inputCap b := by unfold inputCap; omega

theorem Inputs.scale (h : Inputs x u pc b) : x.scale ≤ 40+8*b := by
  rw [Args.scale_eq]
  obtain ⟨_,_,_,_,_,_,_,_,_⟩ := h
  omega

theorem Inputs.depth (h : Inputs x u pc b) : x.j ≤ 48*Nat.pow b 2 := by
  have e := x.ell_le.trans (Nat.mul_le_mul_left 2 h.original)
  refine (Nat.sub_le x.levels 1).trans ?_
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 24 e) h.index).trans_eq
    (by rw [Nat.pow_eq]; ring)

theorem Inputs.scale_le (h : Inputs x u pc b) : x.scale ≤ inputCap b :=
  h.scale.trans (by unfold inputCap; omega)

theorem Inputs.batch (h : Inputs x u pc b) :
    BatchInputs (Batch.fromArgs x) u (inputCap b) := by
  have big : 19*x.scale ≤ inputCap b := (Nat.mul_le_mul_left 19 h.scale).trans
    (Nat.le_add_right ..)
  have small : 4*x.scale ≤ inputCap b := by omega
  have dim : 15*x.d+x.tail ≤ inputCap b := by
    have d := h.split
    have l := h.rank
    unfold Args.tail inputCap
    omega
  exact ⟨⟨dim,h.depth.trans (Nat.le_add_left ..),h.tape.trans (le_inputCap b)⟩,
    x.arrivals_bits.trans small,x.cap_bits.trans big,x.reps_bits.trans small,
    h.base.trans (le_inputCap b)⟩

theorem Inputs.growth (h : Inputs x u pc b) :
    let t := Batch.fromArgs x
    t.last (reserve t u) ≤ x.f + advance x.reps x.arrivals x.cap (inputCap b) :=
  last_le h.batch.toShape

/-- A single scalar polynomial, allowing the head and leaf estimates
to use the same cap as the raw inputs. -/
def unit (b : ℕ) := 2 * fullUnit (inputCap b) b b

theorem volume_pos (x : Args) : 0 < volume x.reps x.arrivals x.cap :=
  Nat.mul_pos x.reps_pos (Nat.succ_pos _)

/-- The complete repeated cost with separate uniform estimates. -/
theorem cost_le_separate (h : Inputs x u pc b)
    (head : UniformHead mode (Batch.fromArgs x) u p (pc+87+2) H L) :
    FreshForest.cost mode x p u pc ≤
      volume x.reps x.arrivals x.cap * (2 * fullUnit (inputCap b) H L) := by
  have pos := volume_pos x
  rw [← Nat.mul_assoc]
  exact (cost_le_fullUnit h.batch h.scale_le (h.site.trans (le_inputCap b)) head).trans
    (Nat.mul_le_mul_right _ (by omega))

/-- No assumption about a valid layout, positive dimensions, mode, or
relationships among the cursor indices enters this scalar inequality. -/
theorem cost_le (h : Inputs x u pc b)
    (head : UniformHead mode (Batch.fromArgs x) u p (pc+87+2) b b) :
    FreshForest.cost mode x p u pc ≤ volume x.reps x.arrivals x.cap * unit b :=
  cost_le_separate h head

#print axioms jump
#print axioms setupCost
#print axioms visitCost
#print axioms charge
#print axioms fullUnit
#print axioms inputCap
#print axioms unit
#print axioms donePC_bits
#print axioms loop_le
#print axioms Inputs.batch
#print axioms cost_le_charge
#print axioms cost_le_separate
#print axioms cost_le

end CVPRelease.TreeTailRate
