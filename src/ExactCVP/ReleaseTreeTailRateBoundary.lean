import ExactCVP.ReleaseTreeTailRateForest

/-! # Boundary checks on the actual widths, maxima and placements -/

namespace CVPRelease.TreeTailRate.Boundary

open ForestLoop (Batch)
open FreshForest (args job edge reserve)
open TreeHead.Boundary (empty empty_count mixed)
open CVP.BinaryFiber (Maps)

/-- The shift from PC 3 takes the address in the leaf radius from 31 to 33.
The extra bit in `inner_radius` really can be needed. -/
theorem carry {d r D c : ℕ} (J : LeafBatch.Job d r D c) (pc : J.pc = 3) :
    (TreeAppend.inner J).R = J.R+1 := by
  simp only [LeafBatch.Job.radius_eq, TreeAppend.inner, EndLeaf.baseBits, PickRow.baseBits,
    ScalarBounds.bits_eq_size,pc]
  have a : (3+28 : ℕ).size = 5 := by decide
  have b : (3+2+28 : ℕ).size = 6 := by decide
  omega

def ports : FreshForest.Ports := ⟨258,259,259,259⟩
def zero : Batch := ⟨0,0,0,0,0,0,265⟩

theorem zero_cells :
    reserve zero empty = 44 ∧ zero.last (reserve zero empty) = 265 ∧
    volume 0 0 0 = 0 ∧ R 0 = 488 ∧ (spaceCap 0).size = 10 := by
  have gen (q : EndLeaf.Request 0 0 0 0) (h : q.reader.count = 15) : reserve zero q = 44 := by
    change 0 + q.reader.count + 0 + 1*29 = 44
    rw [h]
  rw [gen empty empty_count]
  decide

theorem zero_box : InBox zero empty 0 0 0 :=
  ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

theorem zero_inputs : BatchInputs zero empty 15 := by
  refine ⟨⟨by decide,by decide,?_⟩,by decide,by decide,by decide,by decide⟩
  exact empty_count.le

/-- At f = 0 the required layout fails. This cursor is nevertheless
included in the maximum and all the address estimates still apply. -/
theorem below_base (mode : Bool) :
    let a := args zero ports 0 0 0
    let J := job mode zero a empty (3+87+2) empty.M
    a.p < zero.base ∧ ¬ TreeEdge.Layout J (edge zero a) ∧
    Addresses J (pointerCap 15) ∧
    TreeAppend.width J (edge zero a) ≤ R (9+J.R+J.W.width) ∧
    FreshForest.tailPrice mode zero empty a (3+87+2) ≤ poly (9+J.R+J.W.width) := by
  intro a J
  have words : Counters a (9+J.R+J.W.width) := by
    have le : 9 ≤ 9+J.R+J.W.width := by omega
    have z : 0 ≤ 9+J.R+J.W.width := Nat.zero_le _
    exact ⟨z,z,z,(show (265:ℕ).size ≤ 9 by decide).trans le,z⟩
  have leaf : LeafBounds mode zero empty a (3+87+2) (9+J.R+J.W.width) := by
    intro M
    have eq : M = empty.M := funext fun i => Fin.elim0 i
    rw [eq]
    change J.R ≤ 9+J.R+J.W.width ∧ J.W.width ≤ 9+J.R+J.W.width
    omega
  refine ⟨show 0 < 265 by decide,fun lay => ?_,
    addresses zero_inputs (p := ports) ⟨by decide,by decide,by decide,by decide⟩
      (pc := 3) (by decide) zero_box mode empty.M,
    width_le (job_inputs words leaf empty.M),?_⟩
  · exact (by decide : ¬ 256 < 0) lay.high
  · have h := tailPrice_le words leaf
    rw [show a.k+a.cap+1 = 1 from rfl,one_mul] at h
    exact h

theorem zero_loop (mode : Bool) (pc u : ℕ) :
    ForestLoop.cost zero (reserve zero empty) u pc (FreshForest.code mode) =
      ForestLoop.finalFee zero (reserve zero empty) pc (FreshForest.code mode) := by
  rw [ForestLoop.cost,show zero.count = 0 from rfl,zero_mul,zero_add]

open LinftySVP.Algorithm (State Program run addressBits)
open LinftySVP.Algorithm.Structured (testState testState_pc)

/-- Both branches execute even at zero repetitions. No body instruction
is fetched and the entire memory is preserved. -/
theorem zero_exit {P : Program} {s : State} (mode : Bool) (u : ℕ)
    (live : s.halted = false) (none : s.mem 119 = 0) (ptr : s.mem 113 = 265)
    (site : Guest.Placed P s.pc (ForestLoop.code (FreshForest.code mode) s.pc)) :
    ∃ z, run P 2 s = PMF.pure z ∧ z.halted = false ∧ z.mem = s.mem ∧
      z.pc = ForestLoop.donePC (FreshForest.code mode) s.pc ∧
      z.time ≤ s.time + ForestLoop.cost zero (reserve zero empty) u s.pc (FreshForest.code mode) := by
  let dest := ForestLoop.donePC (FreshForest.code mode) s.pc
  let y := testState 119 (s.pc+2) s
  have sites := ForestLoop.sites site
  have first := Clear.Path.jump (E := ∅) (value := 0) live sites.test none
  have loc : y.pc = s.pc+1 := by simp [y,testState_pc,none]
  have fetch : P[y.pc]? = some (.jmpPos 113 dest) := loc.symm ▸ sites.leave
  have last := Clear.Path.jump (E := ∅) (value := 265) (s := y) first.live fetch ptr
  have both := first.join last
  refine ⟨_,both.run_eq,both.live,rfl,?_,?_⟩
  · have pos : 0 < y.mem 113 := by change 0 < s.mem 113; rw [ptr]; decide
    exact (testState_pc 113 dest y).trans (ite_eq_left pos)
  · rw [both.time,zero_loop]
    change s.time + (1 + 7 + addressBits (s.pc+2) + 0 + (1 + 7 + addressBits dest + 9)) ≤
      s.time + (9 + addressBits (s.pc+2) + 0 +
        (9 + addressBits dest + (zero.last (reserve zero empty)).size))
    rw [zero_cells.2.1]
    have : (265:ℕ).size = 9 := by decide
    omega

/-- A matrix with both dimensions nonzero, with the final slot occupied
and the original count still pending. This box corner violates room. -/
def positive : Batch := ⟨1,1,1,3,1,2,600⟩

theorem terminal_corner (M : Maps 15 1) :
    let t := positive
    let f := t.last (reserve t mixed)
    let a := args t ports f t.slots t.count
    let direct := job false t a mixed (3+87+2) M
    let cached := job true t a mixed (3+87+2) M
    InBox t mixed f t.slots t.count ∧ t.slots < a.used + a.remaining*t.cap ∧
    direct.pc = 257 ∧ cached.pc = 400 ∧ cached.dst = direct.dst+34 ∧
    f < direct.dst ∧ TreeEdge.ceiling cached (edge t a) ≤ f+reserve t mixed := by
  intro t f a direct cached
  refine ⟨⟨le_rfl,le_rfl,le_rfl⟩,show 2 < 2 + 2*1 by decide,rfl,rfl,?_,?_,
    ceiling_le true t mixed ports (3+87+2) f t.slots t.count M⟩
  · change f + 15 + 256 + 16 + 15 + 34 + mixed.reader.count + 16 =
      f + 15 + 256 + 16 + 15 + mixed.reader.count + 16 + 34
    omega
  · change f < f + 15 + 256 + 16 + 15 + mixed.reader.count + 16
    omega

#print axioms carry
#print axioms zero_cells
#print axioms below_base
#print axioms zero_loop
#print axioms zero_exit
#print axioms terminal_corner

end CVPRelease.TreeTailRate.Boundary
