import ExactCVP.ReleaseGridArgsPlaced

/-!
# The separate tolerance handoff

Registers 132 and 133 contain an unreduced positive pair. Register 122
is the saved label count. Only 134 and 135 change. In particular, a
zero label count produces zero over the original denominator.
-/

namespace CVPRelease.GridArgs

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open Edge (ExactRun)
open Spec (Basis Coeff)
open CVP.Parameters (Schedule hot cold labels table)

open LinftySVP.Algorithm (space run_one)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open DenomRAM (addrLen addrLen_eq)
open GridRAM (WriteBound)

variable {P : Program} {u z : State} {s v : Memory} {W : Window}
  {x y n H o : ℕ} {c : Schedule}

def toleranceOps : Ops :=
  [.mul r[134] r[122] r[132], .const r[135] 1, .mul r[135] r[133] r[135]]

def toleranceText : Text := block toleranceOps
def toleranceCode (pc : ℕ) : Program := GridRAM.image toleranceText pc
def toleranceWrites : Finset ℕ := {134,135}
def toleranceWidth (n xBits yBits : ℕ) := n + xBits + yBits + 1
def toleranceTime (n xBits yBits pcBits : ℕ) :=
  clock (toleranceWidth n xBits yBits) 3 3 pcBits

theorem tolerance_size : (lowered toleranceText).size = 3 := rfl
theorem tolerance_length (pc : ℕ) : (toleranceCode pc).length = 3 := by
  rw [toleranceCode, GridRAM.image, LinftySVP.Algorithm.Structured.fragment_length, tolerance_size]

theorem tolerance_clean : RSA.Machine.Primitives.coinFree (lowered toleranceText) = true := rfl
theorem tolerance_direct (pc : ℕ) : (toleranceCode pc).all GridRAM.direct = true := rfl
theorem tolerance_regular : GridRAM.Regular toleranceText := ⟨fun _ => rfl, rfl⟩

/-- Specification decoder for an arbitrary pair of physical words. -/
def ratioAt (v : ℕ → ℤ) (i : ℕ) : ℚ :=
  RationalChart.Exact.div (RationalChart.Exact.integer (v i))
    (RationalChart.Exact.integer (v (i+1)))

theorem ratioAt_eq (v : ℕ → ℤ) (i : ℕ) : ratioAt v i = (v i : ℚ) / (v (i+1) : ℚ) := by
  rw [ratioAt, RationalChart.Exact.div_eq, RationalChart.Exact.integer_eq,
    RationalChart.Exact.integer_eq]

/-- Physical representation and decoding are stated together. -/
structure Tolerance (c : Schedule) (n x y : ℕ) (v : Memory) : Prop where
  tags : v 122 = (labels c n : ℤ)
  source : GridRAM.PairAt v 132 (x,y)
  pos : 0 < x ∧ 0 < y
  target : GridRAM.PairAt v 134 (labels c n * x, y)
  nonnegative : 0 ≤ v 134
  positive : 0 < v 135
  value : ratioAt v 134 = ActualTags.tolerance c n ((x:ℚ)/y)
  numeratorBits : bits (v 134) ≤ n + x.size
  denominatorBits : bits (v 135) = y.size

theorem Tolerance.decode (h : Tolerance c n x y v) :
    ratioAt v 134 = ActualTags.tolerance c n (GridSolve.decode (x,y)) := by
  rw [h.value, GridSolve.decode_eq]

theorem Tolerance.physical (h : Tolerance c n x y v) :
    ratioAt v 134 = ActualTags.tolerance c n (ratioAt v 132) := by
  have hx : v 132 = (x:ℤ) := h.source.1
  have hy : v 133 = (y:ℤ) := h.source.2
  rw [h.value]
  simp [ratioAt_eq, hx, show v (132+1) = (y:ℤ) from hy]

theorem tolerance_exact_in (room : 256 < W.hi)
    (fit : toleranceWidth n x.size y.size ≤ (W.env 0).width)
    (tags : s 122 = (labels c n : ℤ)) (pair : GridRAM.PairAt s 132 (x,y))
    (hx : 0 < x) (hy : 0 < y) :
    ∃ v, ExactRun W toleranceText s v 3 toleranceWrites ∧ Tolerance c n x y v := by
  have num : s 132 = (x : ℤ) := pair.1
  have den : s 133 = (y : ℤ) := pair.2
  have := nested c n
  have tl : (labels c n).size ≤ n := (Setup.size_self _).trans (by omega)
  unfold toleranceWidth at fit
  let v := evalBlock toleranceOps s
  have path : ExactRun W toleranceText s v 3 toleranceWrites := by
    refine ExactRun.ofBlock toleranceOps ?_ ?_
    · simp [toleranceOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
        memoryAddresses, operands, Finsupp.update_apply, tags, num, den,
        addressBits, FasterSVP.RAM.bitsN, show bits (1:ℤ) = 1 from rfl]
      omega
    · simp [toleranceOps, writesIn, Named.Op.lower, writeAddress, toleranceWrites]
  have target : v 134 = ((labels c n * x : ℕ) : ℤ) ∧ v 135 = (y : ℤ) := by
    simp [v, toleranceOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, tags, num, den]
  refine ⟨v, path, (path.frame 122 (by decide)).trans tags,
    ⟨(path.frame 132 (by decide)).trans num, (path.frame 133 (by decide)).trans den⟩,
    ⟨hx, hy⟩, target, ?_, ?_, ?_, ?_, ?_⟩
  · rw [target.1]; exact Int.natCast_nonneg _
  · rw [target.2]; exact Int.natCast_pos.mpr hy
  · rw [ratioAt_eq]
    change (v 134 : ℚ) / (v 135 : ℚ) = _
    rw [target.1, target.2, ActualTags.tolerance_eq, Int.cast_natCast, Int.cast_natCast,
      Nat.cast_mul, mul_div_assoc]
  · rw [target.1, Setup.bits_nat]
    exact ScalarBounds.size_mul tl le_rfl
  · rw [target.2, Setup.bits_nat]

theorem tolerance_exact (tags : s 122 = (labels c n : ℤ)) (pair : GridRAM.PairAt s 132 (x,y))
    (hx : 0 < x) (hy : 0 < y) :
    ∃ v, ExactRun (window (toleranceWidth n x.size y.size)) toleranceText s v 3
      toleranceWrites ∧ Tolerance c n x y v :=
  tolerance_exact_in (by decide : 256 < 258) (window_fits _) tags pair hx hy

theorem tolerance_runs (tags : s 122 = (labels c n : ℤ)) (pair : GridRAM.PairAt s 132 (x,y))
    (hx : 0 < x) (hy : 0 < y) :
    Runs (window (toleranceWidth n x.size y.size)) toleranceText s 3 toleranceWrites
      (Tolerance c n x y) := by
  obtain ⟨_, path, out⟩ := tolerance_exact tags pair hx hy
  exact path.runs out

theorem Result.keep (h : Result c n H o s) (fr : SameOutside toleranceWrites s v) :
    Result c n H o v := by
  have i := h.input
  have d := h.counters
  exact ⟨⟨(fr 240 (by decide)).trans i.rank, (fr 251 (by decide)).trans i.divisor,
    (fr 231 (by decide)).trans i.level, (fr 105 (by decide)).trans i.total,
    (fr 224 (by decide)).trans i.base⟩,
    ⟨(fr 120 (by decide)).trans d.upper, (fr 121 (by decide)).trans d.lower,
    (fr 122 (by decide)).trans d.tags, (fr 123 (by decide)).trans d.hotTable,
    (fr 124 (by decide)).trans d.coldTable, (fr 125 (by decide)).trans d.trials,
    (fr 126 (by decide)).trans d.forest, (fr 127 (by decide)).trans d.shorter⟩⟩

theorem tolerance_placed (tags : u.mem 122 = (labels c n : ℤ))
    (pair : GridRAM.PairAt u.mem 132 (x,y)) (hx : 0 < x) (hy : 0 < y)
    (live : u.halted = false) (here : At P u.pc (toleranceCode u.pc)) :
    ∃ z, Placed toleranceText toleranceWrites (toleranceWidth n x.size y.size) 3 P u z ∧
      Tolerance c n x y z.mem ∧ run P 3 u = PMF.pure z ∧ z.pc = u.pc+3 ∧ z.halted = false ∧
      z.time ≤ u.time + toleranceTime n x.size y.size (addrLen u.pc) ∧
      z.peak ≤ max u.peak (space u.mem + extraSpace 2 (toleranceWidth n x.size y.size)) ∧
      PrefixIn toleranceText u.mem 3 toleranceWrites ∧
      SameOutside toleranceWrites u.mem z.mem ∧ ∀ fuel, run P (3+fuel) u = run P fuel z := by
  obtain ⟨v, path, out⟩ := tolerance_exact tags pair hx hy
  obtain ⟨w, hw, call⟩ := place path tolerance_regular (by rw [tolerance_size]; decide)
    tolerance_direct rfl live here
  refine ⟨w, call, hw.symm ▸ out, call.law, call.pc, call.live, call.time tolerance_size le_rfl,
    ?_, call.path.writes, call.path.frame, call.resume⟩
  have low : ∀ a ∈ toleranceWrites, a ≤ 256 := by simp [toleranceWrites]
  have bound := call.peak_at low le_rfl call.member
  rw [show toleranceWrites.card = 2 by decide] at bound
  exact bound

#print axioms ratioAt
#print axioms toleranceText
#print axioms toleranceCode
#print axioms toleranceTime
#print axioms tolerance_runs
#print axioms tolerance_placed
#print axioms Tolerance.physical

end CVPRelease.GridArgs
