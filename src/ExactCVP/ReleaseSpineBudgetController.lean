import ExactCVP.ReleaseSpineBudgetOriginal

/-!
# Charging the existing ForestLoop price

This is a numerical interface to the actual price function. A tree may
reserve exponentially many words. Only the bit lengths of that increment,
the incoming base and the end PC enter the control cost. No execution or
memory premise is needed for the inequality.
-/

namespace CVPRelease.SpineBudget

open ForestArgs (Args)
open ForestLoop (Batch Kernel donePC)
open Spine (Frame)
open SpineLaw (Agreement History Table joint confidence edges)
open ForestCost (total)
open RecPlan (fair)
open CVP.Parameters (Cost HasRate)
open LinkRate (rank_rate const_rate)

variable {n p B U d a addr : ℕ} {x : Args} {A : Spec.Basis p n} {t : Fin p → ℚ} {q : ℚ}
    {back : List (Frame n)} {h : History} {F T : Cost}

/-- Parameters supplied to the physical loop for one forest. -/
structure Site where
  body : Kernel
  pc : ℕ
  step : ℕ
  unit : ℕ

/-- Evaluate the actual loop price with integer logarithms. -/
def Site.price (s : Site) (x : Args) :=
  let pc := s.pc+87
  let batch := Batch.fromArgs x
  let header := 9 + ScalarBounds.bits (pc+2) + ScalarBounds.bits batch.count
  let skip := fun dst => 9 + ScalarBounds.bits dst + ScalarBounds.bits (batch.last s.step)
  ForestArgs.timeBudget x s.pc +
    (batch.count * (header + (s.unit + skip pc)) + (header + skip (donePC s.body pc)))

theorem Site.price_eq (s : Site) (x : Args) :
    s.price x = ForestLoop.price s.body x s.step s.unit s.pc := by
  simp only [Site.price,ScalarBounds.bits_eq_size]
  rfl

/-- Interface to a later per-tree implementation. The bound on unit
is for one tree, including its arrival and root capacities. -/
structure Site.Fits (s : Site) (x : Args) (B U : ℕ) : Prop where
  base : x.f.size ≤ B
  destination : (donePC s.body (s.pc+87)).size ≤ B
  increment : s.step.size ≤ B
  tree : s.unit ≤ items x * U

/-- Schedule fields common to the two modes, also at rank zero. -/
structure Shape (n : ℕ) (x : Args) : Prop where
  original : x.n = n
  rank : x.l ≤ n
  room : 15*x.d ≤ x.l
  exponent : x.a ≤ n
  index : x.i ≤ (2*n)^3
  confidence : x.b ≤ 6

theorem emit_shape {f g : Frame n} (ok : GridSolve.allowed A d q = true)
    (law : Agreement A t q (confidence n) back) (edge : (f,g) ∈ edges back) (addr : ℕ) :
    Shape n (ForestArgs.emitArgs n g.cols g.result.index addr) := by
  have e := emission law ok edge addr
  exact ⟨rfl,Nat.sub_le ..,Nat.zero_le _,Nat.sub_le ..,
    e.index.2.trans (Nat.pow_le_pow_left (logarithm_le n) 3),le_rfl⟩

theorem original_shape (ok : GridSolve.allowed A d q = true) (ha : a ≤ n) (addr : ℕ) :
    Shape n (original A q d a addr) := by
  have le := (filter_cut ok).2.1
  exact ⟨rfl,le_rfl,show 15*d ≤ n by omega,ha,
    index_le (InputBounds.index_le (Projector.squares A) q n),show 4 ≤ 6 by decide⟩

def scale (n B : ℕ) := 46 + 5*n + Nat.pow (2*n) 3 + 2*B

def branch (n B : ℕ) := 9 + B + (28*scale n B + B + 2)

/-- Setup, both jumps per repetition, both exit jumps, tree work and
an allowance for each captured row at the same unit price. -/
def control (n B U : ℕ) := 139904 * Nat.pow (scale n B) 3 + (4 * branch n B + U)

def controller (F T : Cost) : Cost := fun n L => control n (F n L) (T n L)

theorem scale_rate (hf : HasRate F 0) : HasRate (fun n L => scale n (F n L)) 0 :=
  (((const_rate 46).add (LinkRate.scale_rate 5 rank_rate)).add
    (SvcRate.pow_rate (LinkRate.scale_rate 2 rank_rate) 3)).add (LinkRate.scale_rate 2 hf)

theorem controller_rate (hf : HasRate F 0) (ht : HasRate T 0) :
    HasRate (controller F T) 0 := by
  have small := scale_rate hf
  have jump : HasRate (fun n L => branch n (F n L)) 0 :=
    ((const_rate 9).add hf).add (((LinkRate.scale_rate 28 small).add hf).add (const_rate 2))
  exact (LinkRate.scale_rate 139904 (SvcRate.pow_rate small 3)).add
    ((LinkRate.scale_rate 4 jump).add ht)

variable {s : Site}

theorem meter_le (shape : Shape n x) (fit : s.Fits x B U) :
    ForestArgs.meter x s.pc ≤ scale n B := by
  have pc : s.pc.size ≤ B :=
    (Nat.size_le_size (show s.pc ≤ donePC s.body (s.pc+87) by
      unfold donePC ForestLoop.endPC; omega)).trans fit.destination
  rw [ForestArgs.meter_eq, scale, Nat.pow_eq, shape.original]
  have := shape.rank
  have := shape.room
  have := shape.exponent
  have := shape.index
  have := shape.confidence
  have := fit.base
  omega

theorem counters (shape : Shape n x) (fit : s.Fits x B U) :
    let batch := Batch.fromArgs x
    x.scale ≤ scale n B ∧ batch.count.size ≤ 4*scale n B ∧
      batch.start.size ≤ 24*scale n B+1 ∧ (batch.last s.step).size ≤ 28*scale n B+B+2 := by
  intro batch
  have small : x.scale ≤ scale n B := (Nat.le_add_right ..).trans (meter_le shape fit)
  have count : batch.count.size ≤ 4*scale n B := x.reps_bits.trans (Nat.mul_le_mul_left _ small)
  have eq : batch.start = x.frontier := by
    have rank : batch.n = x.l := Nat.add_sub_of_le shape.room
    rw [Batch.start,rank]
    rfl
  have start : batch.start.size ≤ 24*scale n B+1 :=
    eq ▸ x.frontier_bits.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ small) _)
  have prod := ScalarBounds.size_mul count fit.increment
  refine ⟨small,count,start,?_⟩
  exact ScalarBounds.size_add (start.trans (by omega)) (prod.trans (by omega))

theorem loop_jumps (shape : Shape n x) (fit : s.Fits x B U) :
    let batch := Batch.fromArgs x
    let pc := s.pc+87
    ForestLoop.header batch pc ≤ branch n B ∧ ForestLoop.skip batch s.step pc ≤ branch n B ∧
      ForestLoop.skip batch s.step (donePC s.body pc) ≤ branch n B := by
  intro batch pc
  obtain ⟨_,count,_,last⟩ := counters shape fit
  have stop := fit.destination
  have start : pc.size ≤ B := (Nat.size_le_size (show pc ≤ donePC s.body pc by
    unfold donePC ForestLoop.endPC; omega)).trans stop
  have test : (pc+2).size ≤ B := (Nat.size_le_size (show pc+2 ≤ donePC s.body pc by
    unfold donePC ForestLoop.endPC; omega)).trans stop
  refine ⟨Nat.add_le_add (Nat.add_le_add_left test 9) (count.trans (by omega)),
    Nat.add_le_add (Nat.add_le_add_left start 9) last,
    Nat.add_le_add (Nat.add_le_add_left stop 9) last⟩

theorem price_le (shape : Shape n x) (fit : s.Fits x B U) :
    s.price x ≤ volume x * control n B U := by
  rw [Site.price_eq]
  let I := items x
  let V := volume x
  let J := branch n B
  let batch := Batch.fromArgs x
  let pc := s.pc+87
  have positive : 0 < I := Nat.succ_pos _
  have vp : 0 < V := volume_pos _
  obtain ⟨header,skip,exitFee⟩ := loop_jumps shape fit
  have setup := (ForestArgs.cubic x s.pc).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (meter_le shape fit) 3))
  have fee : ForestLoop.fee batch s.step s.unit pc ≤ I * (2*J+U) := by
    have le : 2*J ≤ I * (2*J) := Nat.le_mul_of_pos_left _ positive
    rw [Nat.mul_add]
    exact (Nat.add_le_add header (Nat.add_le_add fit.tree skip)).trans
      (show J + (I * U + J) ≤ I * (2*J) + I * U by omega)
  have last : ForestLoop.finalFee batch s.step pc s.body ≤ V * (2*J) :=
    (Nat.add_le_add header exitFee).trans ((two_mul J).symm.trans_le
      (Nat.le_mul_of_pos_left _ vp))
  have repeatFee : batch.count * ForestLoop.fee batch s.step s.unit pc ≤ V * (2*J+U) := by
    refine (Nat.mul_le_mul_left _ fee).trans_eq ?_
    change x.reps * (I * (2*J+U)) = I * x.reps * (2*J+U)
    rw [← Nat.mul_assoc, Nat.mul_comm x.reps]
  have once := setup.trans (Nat.le_mul_of_pos_left _ vp)
  refine (Nat.add_le_add once (Nat.add_le_add repeatFee last)).trans_eq ?_
  change V * _ + (V * (2*J+U) + V * (2*J)) = V * (_ + (4*J+U))
  rw [← Nat.mul_add, ← Nat.mul_add]
  congr 2
  omega

/-- One controller per edge, one original controller and one scan of
each shared child. The numerical assumptions are local to the actual
calls, and the allowance for the scan has no repetition factor. -/
theorem controllers (law : Agreement A t q (confidence n) back)
    (ok : GridSolve.allowed A d q = true) (ha : a ≤ n)
    (mem : h ∈ (joint fair A t (confidence n) back).support)
    (base : Frame n → ℕ) (aux : Edge n → Site) (main : Site)
    (step : ∀ e ∈ edges back, (aux e).Fits (emitted base e) B U)
    (list : main.Fits (original A q d a addr) B U) :
    total (fun e => (aux e).price (emitted base e)) (edges back) +
      main.price (original A q d a addr) + scans h * U ≤ budget n d a * control n B U := by
  have le : U ≤ control n B U := (Nat.le_add_left ..).trans (Nat.le_add_left ..)
  have paid := pay law ok mem base addr a (control n B U)
    (fun e => (aux e).price (emitted base e)) (main.price (original A q d a addr))
    (fun z => z.length * U) (fun e he => price_le (emit_shape ok law he _) (step e he))
    (price_le (original_shape ok ha _) list) (fun _ _ => Nat.mul_le_mul_left _ le)
  rw [ForestCost.total_mul] at paid
  exact paid

end CVPRelease.SpineBudget
