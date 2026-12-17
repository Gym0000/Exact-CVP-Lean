import ExactCVP.ReleaseTreeHeadCacheLaw

/-! # Explicit uniform polynomial for the cache variant -/

namespace CVPRelease.TreeHead.Cached

open LinftySVP.Algorithm (Memory State Program bits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber
open EndLeaf (Request)
open ShearRAM (rowLen batchText batchWrites batchTicks)

variable {d r D c : ℕ} {a : Args} {q : Request d r D c} {M : Maps (15*d) r}
    {m u v : Memory} {P : Program} {s t z : State}
variable {w y : State} {j : ℕ} {out mid before ports ret : Maps (15*d) r → State}
    {lengths : Maps (15*d) r → ℕ}

def frontierBits (a : Args) (n : ℕ) := a.p.size + 2*n.size + 4

def widthBound (a : Args) (q : Request d r D c) :=
  cacheBits q + a.j + 2 + frontierBits a (15*d+r)

def rowPolynomial (n w c : ℕ) := c*(24*n^2 + 24*n*w + 63*n + 24*w + 68) + 7

def portBound (a : Args) (q : Request d r D c) (pc : ℕ) :=
  let n := 15*d+r
  let F := frontierBits a n + 2*n.size + 4
  2*F + n.size + c.size + 3*q.nOrig.size + (LeafPorts.stride q).size +
    a.k.size + 2*q.xs.length.size + q.nOrig^3 + (pc.size+10) + 23

/-- The chart part of the meter is the maximum bit length of the
integer chart words. It is computed only in the specification. -/
def polynomial (a : Args) (q : Request d r D c) (pc : ℕ) :=
  let n := 15*d+r
  let w := widthBound a q
  (28+(saveWidth a d r+12)^2)*8 +
    MatrixDraw.timeBudget n a.j a.p.size (pc.size+9) +
    (28+(wireWidth a q+12)^2)*14 +
    (28+(n.size+c.size+frontierBits a n+12)^2)*12 +
    ShearRAM.unitCost n w (w+2*n+5+(pc.size+10)) * rowPolynomial n w c +
    LeafPorts.fee (portBound a q pc)

theorem width_le (a : Args) (q : Request d r D c) : width a q ≤ widthBound a q :=
  Nat.add_le_add_left (MatrixDraw.next_bits (a.draw d r)) _

theorem pc_le (pc : ℕ) : (pc+273).size ≤ pc.size+10 :=
  ScalarBounds.size_add (Nat.le_add_right ..) ((by decide : (273:ℕ).size ≤ 9).trans
    (Nat.le_add_left ..))

theorem frontier_le (a : Args) (q : Request d r D c) :
    (bases a d r c).free.size ≤ frontierBits a (15*d+r) + 2*(15*d+r).size + 4 := by
  let n := 15*d+r
  have cut : c.size ≤ n.size := Nat.size_le_size q.hk
  have two : (2:ℕ).size ≤ 2 := by decide
  have row : (rowLen n).size ≤ n.size+3 := by
    apply ScalarBounds.size_add
    · omega
    · exact (ScalarBounds.size_mul two le_rfl).trans (by omega)
  have prod : (c*rowLen n).size ≤ n.size + (n.size+3) := ScalarBounds.size_mul cut row
  have b : (a.draw d r).next.size ≤ frontierBits a n := MatrixDraw.next_bits _
  change ((a.draw d r).next+c*rowLen n).size ≤ frontierBits a n + 2*n.size + 4
  apply ScalarBounds.size_add <;> omega

theorem ports_le (a : Args) (q : Request d r D c) (pc : ℕ) :
    LeafPorts.budget q (bases a d r c) a.k (pc+273) ≤ portBound a q pc := by
  have := pc_le pc
  have := frontier_le a q
  simp only [LeafPorts.budget,portBound]
  omega

theorem rows_le (a : Args) (q : Request d r D c) :
    rowCost a q ≤ rowPolynomial (15*d+r) (widthBound a q) c := by
  rw [rowCost,ShearRAM.batchTicks_polynomial]
  have h := width_le a q
  have := Nat.mul_le_mul_left (24*(15*d+r)) h
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  omega

theorem polynomial_bound (a : Args) (q : Request d r D c) (pc : ℕ) :
    timeBudget a q pc ≤ polynomial a q pc := by
  have next : (a.draw d r).next.size ≤ frontierBits a (15*d+r) := MatrixDraw.next_bits _
  have u : ShearRAM.unitCost (15*d+r) (width a q)
      (width a q+2*(15*d+r)+5+(pc+273).size) ≤ ShearRAM.unitCost (15*d+r) (widthBound a q)
      (widthBound a q+2*(15*d+r)+5+(pc.size+10)) := by
    have := pc_le pc
    have := width_le a q
    unfold ShearRAM.unitCost
    exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) 2)
  have prep := ScheduleRAM.budget_mono (n := 12)
    (Nat.add_le_add_left next ((15*d+r).size+c.size))
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add le_rfl (draw_mono (pc_bits (by decide)))) le_rfl) prep.2)
    (Nat.mul_le_mul u (rows_le a q))) (fee_mono (ports_le a q pc))

theorem Execution.tailSafe (e : Execution a q P s t out mid before ports ret lengths)
    (M : Maps (15*d) r) :
    TapeRAM.PrefixSafe P (out M) (restTicks q (lengths M))
      (polynomial a q s.pc) (restWrites a d r c) := by
  have h₁ := (FasterSVP.RAM.run_mono P 8 s t (by
    change t ∈ (run P 8 s).support
    rw [show run P 8 s = PMF.pure t from e.copy.run_eq]
    exact (PMF.mem_support_pure_iff ..).mpr rfl)).1
  have h₂ := (FasterSVP.RAM.run_mono _ _ _ _
    (e.draw.drawn.call.physical (MatrixDraw.law_mem M))).1
  have paid : (ret M).time ≤ (out M).time + polynomial a q s.pc :=
    (e.time M).trans (Nat.add_le_add (h₁.trans h₂) (polynomial_bound ..))
  have path := e.tailRun M
  exact resources (μ := PMF.pure M) (f := fun _ => ret M)
    (by rw [PMF.pure_map,path]) (fun _ => (e.post M).live) (fun _ => paid) (e.tailWritten M)

#print axioms width_le
#print axioms frontier_le
#print axioms polynomial_bound
#print axioms Execution.tailSafe
end CVPRelease.TreeHead.Cached
