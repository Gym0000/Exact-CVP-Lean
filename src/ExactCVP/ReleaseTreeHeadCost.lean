import ExactCVP.ReleaseTreeHeadRun

/-! # Uniform resource bounds and the physical distribution of the return -/

namespace CVPRelease.TreeHead

open LinftySVP.Algorithm (Memory State Program bits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber
open EndLeaf (Request)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm (run_halted)
open scoped ENNReal

variable {d r D c : ℕ} {a : Args} {q : Request d r D c} {M : Maps (15*d) r}
    {m u v : Memory} {P : Program} {s t z : State}

variable {out mid ret : Maps (15*d) r → State}

def startCost (a : Args) (d r pc : ℕ) :=
  Transfers.price save (saveWidth a d r) +
    MatrixDraw.timeBudget (15*d+r) a.j a.p.size (pc+8).size

def wiringCost (a : Args) (q : Request d r D c) (pc : ℕ) :=
  startCost a d r pc + Transfers.price wire (wireWidth a q)

def timeBudget (a : Args) (q : Request d r D c) (pc : ℕ) :=
  wiringCost a q pc + LeafPorts.fee (LeafPorts.budget q (a.bases d r) a.k (pc+130))

def stepBound (a : Args) (q : Request d r D c) :=
  8 + (MatrixDraw.stepBound (15*d+r) a.j +
    (14 + (29+7*(2*q.xs.length.size + q.nOrig^3 + 3))))

theorem ticks_le (h : Valid a q) : ticks a q ≤ stepBound a q :=
  Nat.add_le_add_left (Nat.add_le_add (MatrixDraw.ticks_le (a.draw d r))
    (Nat.add_le_add_left (LeafPorts.polynomial h.positive (a.bases d r) a.k 0).1 _)) _

theorem Start.time (h : Start a q P s t out) (M : Maps (15*d) r) :
    (out M).time ≤ s.time + startCost a d r s.pc := by
  have price := (h.draw.drawn.result M).2.2.2.2.2
  rw [h.copy.next] at price
  exact (price.trans (Nat.add_le_add_right h.copy.paid _)).trans_eq (Nat.add_assoc ..)

theorem Wired.timeWire (h : Wired a q P s t out mid) (M : Maps (15*d) r) :
    (mid M).time ≤ s.time + wiringCost a q s.pc :=
  ((h.second M).paid.trans (Nat.add_le_add_right (h.time M) _)).trans_eq (Nat.add_assoc ..)

theorem Execution.time (e : Execution a q P s t out mid ret) (M : Maps (15*d) r) :
    (ret M).time ≤ s.time + timeBudget a q s.pc := by
  have price := (e.ports M).call.paid.cost
  rw [e.pcWire] at price
  exact (price.trans (Nat.add_le_add_right (e.timeWire M) _)).trans_eq (Nat.add_assoc ..)

/-- A polynomial in input quantities alone. The count, cap, stride,
old counters, original addresses and entry PC need only their bit lengths. -/
def polynomial (a : Args) (q : Request d r D c) (pc : ℕ) :=
  let n := 15*d+r
  let F := a.p.size+2*n.size+4
  let L := 2*F + n.size + c.size + 3*q.nOrig.size + (LeafPorts.stride q).size +
    a.k.size + 2*q.xs.length.size + q.nOrig^3 + (pc.size+9) + 23
  (28+(saveWidth a d r+12)^2)*8 +
    MatrixDraw.timeBudget n a.j a.p.size (pc.size+9) +
    (28+(wireWidth a q+12)^2)*14 + LeafPorts.fee L

theorem pc_bits {pc i : ℕ} (hi : i < 256) : (pc+i).size ≤ pc.size+9 := by
  have : i.size ≤ 8 := Nat.size_le.mpr hi
  exact ScalarBounds.size_add (by omega) (by omega)

theorem fee_mono {A B : ℕ} (h : A ≤ B) : LeafPorts.fee A ≤ LeafPorts.fee B := by
  unfold LeafPorts.fee
  exact Nat.mul_le_mul (Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)) (by omega)

theorem draw_mono {n j b A B : ℕ} (h : A ≤ B) :
    MatrixDraw.timeBudget n j b A ≤ MatrixDraw.timeBudget n j b B := by
  apply Nat.mul_le_mul_right
  unfold MatrixDraw.rate MatrixDraw.addressBound
  exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)

theorem polynomial_bound (a : Args) (q : Request d r D c) (pc : ℕ) :
    timeBudget a q pc ≤ polynomial a q pc := by
  have next : (a.bases d r).free.size ≤ a.p.size + 2*(15*d+r).size + 4 :=
    MatrixDraw.next_bits (a.draw d r)
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
    (draw_mono (pc_bits (by decide))) ) le_rfl) (fee_mono ?_)
  have := pc_bits (pc := pc) (i := 130) (by decide)
  unfold LeafPorts.budget
  omega

/-- A fixed physical distribution with live exits controls every partial
execution, even if the initial peak is below the old sparse memory size. -/
theorem resources {α : Type} {μ : PMF α} {f : α → State} {n b : ℕ} {E : Finset ℕ}
    (finish : run P n s = μ.map f) (live : ∀ x, (f x).halted = false)
    (paid : ∀ x, (f x).time ≤ s.time+b) (wr : WritePrefix P s n E) :
    TapeRAM.PrefixSafe P s n b E := by
  intro i hi u hu
  obtain ⟨z,hz⟩ := (run P (n-i) u).support_nonempty
  have mem : z ∈ (run P n s).support := by
    rw [← Nat.add_sub_of_le hi,run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨u,hu,hz⟩
  rw [finish] at mem
  obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
  have cost := (FasterSVP.RAM.run_mono _ _ _ _ hz).1.trans (paid x)
  have := TapeRAM.run_growth hu
  have lim : TapeRAM.baseline u ≤ TapeRAM.baseline s + 2*b := by omega
  refine ⟨?_,wr.frame i hi u hu,cost,(le_max_left ..).trans lim,(le_max_right ..).trans lim⟩
  by_contra bad
  rw [run_halted _ _ _ (Bool.eq_true_of_not_eq_false bad)] at hz
  exact bad (((PMF.mem_support_pure_iff ..).mp hz) ▸ live x)

/-- Decode by the routing pointer saved in 163. -/
def read (d r : ℕ) (s : State) : Maps (15*d) r :=
  fun i j => Front.bit (decide (s.mem ((s.mem 163).toNat+i.val*r+j.val) = 1))

theorem Kept.readback (h : Kept a q M m z.mem) : read d r z = M := by
  have ptr : z.mem 163 = z.mem 105 := h.rawPtr.trans h.resident.pointers.matrix.symm
  unfold read
  rw [ptr]
  exact h.resident.read

namespace Execution
variable (e : Execution a q P s t out mid ret)
include e

theorem safe : TapeRAM.PrefixSafe P s (ticks a q) (timeBudget a q s.pc)
    (writes (a.draw d r)) :=
  resources e.physical (fun M => (e.post M).live) e.time e.written

theorem stage : FlagImage.Stage P s (stepBound a q + timeBudget a q s.pc)
    (MatrixDraw.law d r) (Post a q s) (TapeRAM.exits (MatrixDraw.law d r) ret (ticks a q)) := by
  refine ⟨Flow.exact_run e.physical ((ticks_le e.entry.valid).trans (Nat.le_add_right ..)),?_,?_⟩
  · rw [TapeRAM.exits,PMF.map_comp]
    exact PMF.map_id _
  · intro x hx
    obtain ⟨M,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    exact ⟨e.post M,(e.time M).trans (Nat.add_le_add_left (Nat.le_add_left ..) _)⟩

theorem observed :
    (run P (ticks a q) s).map (fun z => (read d r z, MatrixDraw.readback d r z,z)) =
      (MatrixDraw.law d r).map (fun M => (M,MatrixDraw.material d r a.j M,ret M)) := by
  rw [e.physical,PMF.map_comp]
  exact congrArg (PMF.map · (MatrixDraw.law d r)) (funext fun M =>
    Prod.ext (e.post M).readback (Prod.ext (e.post M).resident.joint rfl))

theorem probability (M : Maps (15*d) r) :
    (run P (ticks a q) s).map (read d r) M = ((2 : ℝ≥0∞)^(15*d*r))⁻¹ := by
  rw [e.physical,PMF.map_comp,show read d r ∘ ret = id from
    funext fun X => (e.post X).readback,PMF.map_id]
  exact MatrixDraw.law_apply M

theorem resume (more : ℕ) : run P (ticks a q + more) s =
    (MatrixDraw.law d r).bind (fun M => run P more (ret M)) := by
  rw [run_add,e.physical,PMF.bind_map]
  rfl

end Execution

#print axioms polynomial_bound
#print axioms Execution.safe
#print axioms Execution.stage
#print axioms Execution.observed
#print axioms Execution.probability
end CVPRelease.TreeHead
