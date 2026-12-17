import ExactCVP.ReleaseCachePriceBoundary

/-! # A physical test with unequal canonical denominators -/

namespace CVPRelease.CachePrice.Boundary

open Spec (cvpBits)
open LinftySVP.Algorithm (Memory State Program run)
open ActualTags (queries)
open WarmClear.Boundary (line line_rank line_queries point)
open WarmClear (readX readV)
open TapeRAM (Tape)
open HotSetup.Boundary (located fixture)

theorem line_inputs (w : Tape 1) :
    Canonical 256 line (queries line point w).1 ∧ Canonical 256 line (queries line point w).2 := by
  have mat (i j) : (line i j).num.natAbs.size ≤ 3 ∧ (line i j).den.size ≤ 3 := by
    fin_cases i
    fin_cases j
    decide +kernel
  constructor <;> apply canonical line_rank <;>
    apply Wire.cvpBits_length_le_cubic _ _ (by decide : 1 ≤ 3) (by decide : 1 ≤ 3) mat <;>
    intro i <;> fin_cases i <;> rw [line_queries] <;> cases w 0 <;> decide +kernel

/-- The cache at 328 has scale 2 exactly when the other has scale 8.
Both products exchange places as the bit changes. The two actual prices
are covered by the same bound in either case. -/
theorem distinct (old : Memory) (pre rest : Program) :
    let P := pre ++ (HotSetup.code pre.length ++ rest)
    ∃ s : State, s.pc = pre.length ∧ (∀ i ≥ 300, s.mem i = old i) ∧
      ∀ w : Tape 1, ∃ k z, z ∈ (run P k s).support ∧ z.pc = pre.length+820 ∧
        Shifted 256 338 line point w z.mem ∧
        z.mem 299 = s.mem 299 ∧ z.mem 338 = old 338 ∧
        z.mem 316 = (if w 0 then 2 else 8) ∧ z.mem 325 = (if w 0 then 8 else 2) ∧
        z.mem 332 = z.mem 316 ∧ z.mem 337 = z.mem 325 ∧ z.mem 332 ≠ z.mem 337 ∧
        Prices 256 338 328 (readX z.mem 308 1 1) (readV z.mem 308 1 1) (z.mem 316)
          line SpineRAM.seed SpineRAM.small ∧
        Prices 256 338 333 (readX z.mem 317 1 1) (readV z.mem 317 1 1) (z.mem 325)
          line SpineRAM.seed SpineRAM.small := by
  intro P
  obtain ⟨u,src,prior,_,_⟩ := fixture line point old 300 (by decide)
  let s : State := ⟨pre.length,u,false,0,0⟩
  obtain ⟨μ,stage,_⟩ := HotSetup.dirty_stage (x := s) (P := P) (c := true) src
    (fun _ => line_rank) rfl (located pre _ rest)
  refine ⟨s,rfl,prior,?_⟩
  intro w
  have mem := HotSetup.fair_mem w
  rw [← stage.law,PMF.mem_support_map_iff] at mem
  obtain ⟨e,he,rfl⟩ := mem
  have path := (stage.post e he).1
  have o := path.result
  obtain ⟨l,r⟩ := line_inputs e.value
  have both := shifted l r src.low (by decide) o
  have left : e.state.mem 316 = (if e.value 0 then 2 else 8) := by
    refine o.left.scale.trans ?_
    rw [line_queries]
    cases e.value 0 <;> decide +kernel
  have right : e.state.mem 325 = (if e.value 0 then 8 else 2) := by
    refine o.right.scale.trans ?_
    rw [line_queries]
    cases e.value 0 <;> decide +kernel
  have first : e.state.mem 332 = e.state.mem 316 :=
    (o.cached rfl).first.den.trans o.left.scale.symm
  have second : e.state.mem 337 = e.state.mem 325 :=
    (o.cached rfl).second.den.trans o.right.scale.symm
  have quote := both.prices (unreduced.1.toRaw.mono (by decide : 66 ≤ 256)) SpineRAM.small
  simp only [o.ptr.first,o.ptr.second,o.ptr.left,o.ptr.right,Int.toNat_natCast] at quote
  exact ⟨e.ticks,e.state,stage.segment.physical _ he,path.pc,both,
    path.old _ (by decide) (by decide),(path.above _ (by decide)).trans (prior _ (by decide)),
    left,right,first,second,by rw [first,second,left,right]; split <;> decide,quote⟩

#print axioms line_inputs
#print axioms distinct

end CVPRelease.CachePrice.Boundary
