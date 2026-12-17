import ExactCVP.ReleaseAuxEntryBoundary

/-! # Returned words at nonzero placements with arbitrary continuations -/

namespace CVPRelease.AuxEntry

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (Represents cache scale)
open Spec (Basis Coeff)
open PickScan (Fraction)
open ForestArgs (Args emitArgs)
open FlagImage (Local)
open Spine (Frame)
open RationalChart (projectOff)
open CVPBase (gsLengthSq)

namespace Boundary

open LinftySVP.Algorithm (Instr)
variable {v : Memory}

def before : Program := List.replicate 7 .halt

/-- A terminal record may receive an empty table. Its parent chose index
two while this level chose one. The last untouched word is arbitrary. -/
theorem empty_child (old : Guest.Clean 272 v) (after : Program) (time peak : ℕ) :
    let j := terminal []
    let P := host before after
    ∃ s z k, s.pc = 7 ∧ s.time = time ∧ s.peak = peak ∧
      Execution (terminal_valid []) P s z k ∧ run P (ticks j k) s = PMF.pure z ∧
      z.pc = 1089 ∧ z.halted = false ∧ z.mem 271 = v 271 ∧
      WordsAt z.mem 140 [2,1,0,1,1,6,291,1] ∧
      WordsAt z.mem 170 [1,18446744073709551616,1,1,1,1,1,25*2^144,25*2^96,1] ∧
      WordsAt z.mem 180 [274,27,278,280,286,291,1] ∧
      WordsAt z.mem 278 [0,927712935936,0,-54] ∧
      WordsAt z.mem 150 [0,291,291,1,2,291,1,294,j.stride] ∧
      WordsAt z.mem 291 [860651291502992840196096,-50096498540544] ∧
      WordsAt z.mem 294 [4398046511104,1] ∧ 0 < z.mem 158 ∧ markBits z.mem = 0 ∧
      z.mem 113 = 296 ∧ Guest.Clean 296 z.mem ∧
      z.time ≤ time + price (terminal_valid []) 7 := by
  intro j P
  obtain ⟨s,z,k,dirty,pc,t,p,e⟩ := fixture (terminal_valid []) (by decide) old before after time peak
  have out := e.handoff
  have r := out.record
  have c := out.chart
  have data := out.resident.views
  obtain ⟨_,_,_,base,_,pos,_,_,bits0,_⟩ := out.empty rfl
  have hole : z.mem 271 = v 271 :=
    (e.keep.prior _ (by decide) (by decide)).trans (dirty 271 (by decide))
  have addr : s.pc = 7 := pc
  have chart := c.packed
  have pairs := c.widths
  rw [base,Int.toNat_natCast,terminal_chart] at chart
  rw [c.pairs,Int.toNat_natCast,terminal_width] at pairs
  have raw : z.mem 177 = 25*2^144 ∧ z.mem 178 = 25*2^96 := by
    have h : SpineRise.targetPair z.mem = ⟨25*2^144,25*2^96⟩ := r.margin.trans (by rfl)
    exact ⟨congrArg PickScan.Fraction.num h,congrArg PickScan.Fraction.den h⟩
  refine ⟨s,z,k,addr,t,p,e,e.returned,by rw [e.pc,addr],e.localRun.live,hole,out.bank.1,
    ?_,out.bank.2.2,?_,out.bank.2.1,chart,pairs,pos,bits0,c.next,e.keep.clean,?_⟩
  · simp only [wordsAt_cons,wordsAt_nil,and_true]
    exact ⟨r.offset,r.num,r.den,r.index,r.cut,r.stop,r.cols,raw.1,raw.2,r.emit⟩
  · simp only [wordsAt_cons,wordsAt_nil,and_true]
    exact ⟨data.mat 0 (0:Fin 1),data.mat 1 (0:Fin 1),data.vec 0,data.vec 1⟩
  · rw [← t,← addr]
    exact e.localRun.time

/-- A singleton of width zero has no child cells, yet has one individual
weight and one cumulative cell. Its chart starts eleven words later. -/
theorem one_empty_row (old : Guest.Clean 272 v) (after : Program) :
    let j := terminal singleton
    ∃ s z k, Execution (terminal_valid singleton) (host before after) s z k ∧
      z.pc = 1089 ∧ z.mem 150 = 1 ∧ z.mem 151 = 301 ∧ z.mem 152 = 297 ∧
      WordsAt z.mem 300 [4096,4096] ∧ z.mem 155 = 302 ∧
      WordsAt z.mem 302 [860651291502992840196096,-50096498540544] ∧
      WordsAt z.mem 305 [4398046511104,1] ∧ z.mem 158 = (j.stride:ℤ) ∧
      0 < markBits z.mem ∧ z.mem 113 = 307 ∧ Guest.Clean 307 z.mem := by
  intro j
  obtain ⟨s,z,k,_,pc,_,_,e⟩ := fixture (terminal_valid singleton) (by decide) old before after 0 0
  have w := e.weights
  have c := e.physical
  have individual := w.individual
  have sums := w.cumulative
  have chart := c.packed
  have pairs := c.widths
  rw [w.sumsPtr,w.count,Int.toNat_natCast,Int.toNat_natCast,single_weight.1] at individual
  rw [w.sumsPtr,Int.toNat_natCast,single_weight.2] at sums
  rw [c.base,Int.toNat_natCast,terminal_chart] at chart
  rw [c.pairs,Int.toNat_natCast,terminal_width] at pairs
  refine ⟨s,z,k,e,by rw [e.pc,pc];rfl,w.count,w.sumsPtr,w.rowsPtr,?_,c.base,chart,pairs,
    c.stride,?_,c.next,e.keep.clean⟩
  · exact wordsAt_cons.mpr ⟨(wordsAt_cons.mp individual).1,sums⟩
  · rw [e.handoff.mark_length,j.mark_bits,ite_eq_right (by decide)]
    exact Nat.add_pos_right _ (Nat.mul_pos (by decide : 0 < j.cur.cut) c.positive)

/-- A zero first cut leaves the auxiliary call at the original rank.
Two equal negative children remain two distinct rows in both tables. -/
theorem zero_offset (old : Guest.Clean 274 v) (before after : Program) :
    ∃ s z k, Execution mixed_valid (host before after) s z k ∧
      z.pc = before.length+1082 ∧ WordsAt z.mem 140 [2,2,0,2,1,6,303,1] ∧
      WordsAt z.mem 170 [0,1,64,1,1,0,2,9*2^112,9*2^128,1] ∧
      WordsAt z.mem 180 [274,3,280,284,292,303,2] ∧
      WordsAt z.mem 271 [-7,-7,4] ∧ WordsAt z.mem 313 [-7,-7,4] ∧
      WordsAt z.mem 325 mixed.weightWords ∧ WordsAt z.mem 328 mixed.sums ∧
      WordsAt z.mem 331 [9,-63,-18] ∧ WordsAt z.mem 335 [4398046511104,1] ∧
      z.mem 113 = 337 ∧ Guest.Clean 337 z.mem := by
  obtain ⟨s,z,k,_,pc,_,_,e⟩ := fixture mixed_valid (by decide) old before after 17 0
  have r := e.keep.record
  have w := e.weights
  have c := e.physical
  have rows := w.children
  have individual := w.individual
  have sums := w.cumulative
  have chart := c.packed
  have pairs := c.widths
  rw [w.rowsPtr,Int.toNat_natCast] at rows
  rw [w.sumsPtr,w.count,Int.toNat_natCast,Int.toNat_natCast] at individual
  rw [w.sumsPtr,Int.toNat_natCast] at sums
  rw [c.base,Int.toNat_natCast,mixed_chart] at chart
  rw [c.pairs,Int.toNat_natCast,mixed_width] at pairs
  refine ⟨s,z,k,e,by rw [e.pc,pc],e.handoff.bank.1,?_,e.handoff.bank.2.2,?_,rows,individual,sums,
    chart,pairs,c.next,e.keep.clean⟩
  · have margin : SpineRise.targetPair z.mem = ⟨9*2^112,9*2^128⟩ := r.margin.trans (by rfl)
    simp only [wordsAt_cons,wordsAt_nil,and_true]
    exact ⟨r.offset,r.num,r.den,r.index,r.cut,r.stop,r.cols,congrArg PickScan.Fraction.num margin,
      congrArg PickScan.Fraction.den margin,r.emit⟩
  · have table := e.keep.sources.rows
    simp only [wordsAt_cons,wordsAt_nil,and_true]
    exact ⟨table (0:Fin 3) (0:Fin 1),table (1:Fin 3) (0:Fin 1),table (2:Fin 3) (0:Fin 1)⟩

#print axioms empty_child
#print axioms one_empty_row
#print axioms zero_offset

end Boundary
end CVPRelease.AuxEntry
