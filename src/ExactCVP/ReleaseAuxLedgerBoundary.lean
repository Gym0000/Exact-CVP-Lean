import ExactCVP.ReleaseAuxLedgerPhysical

/-! # Boundary checks on the actual call arguments and linked images -/
namespace CVPRelease.AuxLedger.Boundary

open AuxEntry.Boundary (terminal terminal_valid singleton mixed mixed_valid)
open AuxSeal (args child)
open SpineBudget (rowLimit residual volume)
open LinftySVP.Algorithm (Program State bits)
open ListSpine (Entry Ready price law variance)
open FlagImage (Stage)

/-- The coefficient four is attained by the abstract multiplicity bounds.
This equality includes the endpoints R = 0 and U = 0. -/
theorem saturated (R U : ℕ) :
    U + U + U + ((R*3)*U + (R+1)*U) = (R+1)*(4*U) := by ring

/-- The carry in the last address and all 59 width coefficients can
occur simultaneously. The increment is specified only by its size. -/
theorem carry (k price : ℕ) :
    (2^k + 2^k : ℕ).size = k+2 ∧
    RiseFrame.timeBound (2^k) (k+1) (2^k + 2^k : ℕ).size price =
      price + frame (k+1) := by
  have eq : (2^k + 2^k : ℕ).size = k+2 := by
    rw [← Nat.mul_two,← pow_succ,Nat.size_pow]
  refine ⟨eq,?_⟩
  rw [RiseFrame.time_formula,eq,frame]
  change price + 1141 + 38 * (2^k : ℕ).size + 18*(k+1) + 3*(k+2) = _
  rw [Nat.size_pow]
  omega

/-- The end of the eight-word header crosses the 1024 boundary. -/
theorem header_carry :
    AuxEntry.headerPrice (terminal []) (699+316) = 5656 ∧
    AuxEntry.headerPrice (terminal []) (700+316) = 6104 := by decide

/-- A zero first cut permits an auxiliary forest at the full original rank.
These repeated signed child rows are counted separately. -/
theorem full_rank :
    mixed.cur.cols = residual 2 0 ∧ mixed.rows.length = 3 ∧
    (child mixed_valid).length = 3 ∧ (args mixed_valid).slots = rowLimit 2 0 ∧
    (args mixed_valid).slots = 24576 ∧ volume (args mixed_valid) = 49536 ∧
    volume (args mixed_valid) ≤ rowLimit 2 0 * 3 := by
  refine ⟨by decide,by decide,?_,by decide,by decide,by decide,
    (multiplicities mixed_valid (d := 0) (by decide)).2⟩
  rw [AuxSeal.child_eq,SpineLaw.reindex,List.length_map]
  decide

/-- On an unreduced rank-17 basis the filter can hold at equality for
d = 1. Its sole auxiliary call uses split zero, attains the row cap for
d = 1, and satisfies the four-unit inequality at every address. -/
theorem positive_split (t : Fin 17 → ℚ) :
    ∃ A : Spec.Basis 17 17, LinearIndependent ℚ A.col ∧ ¬ Projector.Reduced A ∧
      GridSolve.allowed A 1 1 = true ∧ GridSolve.allowed A 2 1 = false ∧
      (SpineLaw.edges (SpineBudget.backwards A 1)).length = 1 ∧
      ∀ e ∈ SpineLaw.edges (SpineBudget.backwards A 1), ∀ addr U : ℕ,
        let x := SpineBudget.emitted (fun _ => addr) e
        x.d = 0 ∧ x.slots = rowLimit 17 1 ∧
        U + U + U + (volume x * U + (x.slots+1)*U) ≤ (rowLimit 17 1+1)*(4*U) := by
  obtain ⟨A,full,unreduced,yes,no,_,_,len,rank⟩ := SpineBudget.Boundary.positive_split t
  refine ⟨A,full,unreduced,yes,no,len,?_⟩
  intro e he addr U x
  have eq : e.2.cols = residual 17 1 := (rank e he).1
  have rows := congrArg (ForestCost.rows 17 (SpineLaw.confidence 17)) eq
  have slots : x.slots = rowLimit 17 1 :=
    (SpineBudget.emit_eq 17 e.2.cols e.2.result.index addr).2.2.2.1.trans rows
  have vol : volume x ≤ rowLimit 17 1 * 3 :=
    (SpineBudget.emit_le ..).trans (Nat.mul_le_mul_right 3 rows.le)
  exact ⟨rfl,slots,workers_le vol slots.le U⟩

/-- A full local cut makes payload length zero. The two cases still
take different branches and pay for different numbers of table rows. -/
theorem zero_stride :
    (terminal []).cur.remaining = 0 ∧
    (child (terminal_valid [])).length = 0 ∧
    (child (terminal_valid singleton)).length = 1 ∧
    bits ((terminal []).rows.length : ℤ) = 0 ∧
    bits ((terminal singleton).rows.length : ℤ) = 1 ∧
    volume (args (terminal_valid [])) = 22880 ∧
    volume (args (terminal_valid singleton)) = 22880 := by
  simp only [AuxSeal.child_eq,SpineLaw.reindex,List.length_map]
  decide

/-- The earlier index is two, although the current index is one. -/
theorem parent_margin :
    (terminal []).parent.result.index = 2 ∧ (terminal []).cur.result.index = 1 ∧
    SpineRise.parentTicks 2 (terminal []).parent.result.index = 618 ∧
    bits (terminal []).margin.num = 149 ∧ bits (terminal []).margin.den = 101 := by
  decide

/-- A concrete certificate for the actual projected array. Zero stride
allows an arbitrary count, including zero and counts larger than the PC. -/
theorem arrays (ys : SpineLaw.Rows SpineRAM.bottom.remaining) {pc : ℕ}
    (pos : (pc+324).size ≤ 128) (len : ys.length.size ≤ 128) :
    ArrayBounds (terminal ys) pc 128 := by
  let t := terminal []
  have shape : LayerPrice.Shape t.args 2 t.cur.cut 128 := by
    unfold t
    constructor <;> decide
  have columns : GramRAM.Small 128 t.cols t.rhs := by
    unfold t GramRAM.Small Edge.FitsTable Edge.Fits
    decide
  have current : ChartPack.Small t.current 128 := by
    unfold t
    constructor <;> decide
  refine ⟨shape,columns,?_,?_,?_,?_,?_,current,?_,?_,?_,pos⟩
  · exact (by decide : bits (terminal []).den ≤ 128)
  · exact (by decide : bits (terminal []).raw.num ≤ 128)
  · exact (by decide : bits (terminal []).raw.den ≤ 128)
  · intro _ i
    exact Fin.elim0 i
  · rw [AuxEntry.Job.rows_length]; exact len
  · exact (by decide : (terminal []).packedBase.size ≤ 128)
  · exact (by decide : (terminal []).child.size ≤ 128)
  · exact (by decide : (terminal []).cacheBase.size ≤ 128)

theorem empty_price :
    AuxEntry.headerPrice (terminal []) (700+316) ≤ header 128 ∧
    AuxEntry.tableCost (terminal_valid []) (700+324) ≤ LayerPrice.R 128 ∧
    AuxPublish.width (AuxSeal.problem (terminal_valid [])) 0 ≤ 7*128 + 2*marginBits 128 := by
  have h := arrays [] (pc := 700) (by decide) (by decide)
  have cost := table_le (terminal_valid []) h
  rw [show (terminal []).rows.length = 0 by decide,zero_add,one_mul] at cost
  exact ⟨header_le h,cost,publish_width (terminal_valid []) h (by constructor <;> decide)⟩

/-- The full original cut creates no request. There is an actual host run
with zero auxiliary time and zero growth and no component hypotheses. -/
theorem full_cut {m n H g a : ℕ} {D : RootReturn.Data m n} {s : State} {P : Program}
    (entry : Entry D H g a s) (cut : (ListSpine.pick D).cut.val = n)
    (site : Guest.Placed P s.pc (ListSpine.program s.pc)) :
    ListSpine.Budget D H g a 0 0 P s ∧
    ∃ μ, Stage P s (price D H g a 0 0 s.pc) (law D)
      (fun ys z => z.pc = s.pc+5459 ∧ Ready D H g a 0 s ys z) μ ∧
      μ.map (fun e => RiseLoop.readRows (SpineLaw.rank D.A (variance D)) e.state.mem) = law D := by
  have budget : ListSpine.Budget D H g a 0 0 P s := by
    intro v _ r i hi
    have one := RiseLoop.full_cut r.original.start cut
    have len : v.mem 218 = ((ListSpine.desc D H g a).frames.length : ℤ) :=
      r.original.start.output.count
    omega
  exact ⟨budget,ListSpine.run positioned entry budget site⟩

#print axioms saturated
#print axioms carry
#print axioms header_carry
#print axioms full_rank
#print axioms positive_split
#print axioms zero_stride
#print axioms parent_margin
#print axioms arrays
#print axioms empty_price
#print axioms full_cut

end CVPRelease.AuxLedger.Boundary
