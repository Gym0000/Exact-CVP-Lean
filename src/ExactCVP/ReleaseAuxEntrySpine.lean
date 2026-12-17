import ExactCVP.ReleaseAuxEntryHandoff

/-! # Entry from a noninitial SpineRise publication -/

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

open SpineRise (Schedule arguments)
open SpineRAM (actual)
open SpineLaw (Rows goalSq)
variable {m n d i b g F ch : ℕ} {A : Basis m n} {t : Fin m → ℚ}
  {X : Data m n} {y : Column m} {D : ℤ} {fs : List (Frame n)} {seed : Fraction}
  {hi : i+1 < fs.length} {v : Memory} {s : State} {P : Program}

/-- Only the current and immediately preceding records are used. -/
def ofRise (X : Data m n) (y : Column m) (D : ℤ) (A : Basis m n) (t : Fin m → ℚ)
    (g F ch : ℕ) (seed : Fraction) (fs : List (Frame n)) (i : ℕ)
    (hi : i+1 < fs.length) (xs : Rows fs[i+1].remaining) : Job m n :=
  let prev := fs[i]'(Nat.lt_of_succ_lt hi)
  ⟨X,y,D,A,t,g,F,ch,prev,fs[i+1],actual seed i prev,actual seed (i+1) fs[i+1],xs⟩

theorem from_record (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (schedule : Schedule (gsLengthSq A) seed fs b)
    (rise : SpineRise.Result d seed fs (i+1) hi v)
    (xs : Rows fs[i+1].remaining) (layout : LayerCache.Layout g F m n)
    (high : 265 ≤ ch) (stop : ch+xs.length*fs[i+1].remaining ≤ F) :
    let j := ofRise X y D A t g F ch seed fs i hi xs
    Valid j ∧ Record j v ∧
    (∀ split cap, arguments v split cap j.afterCache = j.args) ∧
    j.raw = NextNorm.pack j.cur.variance ∧
    j.parent.result.variance.map NextNorm.pack = some (SpineRise.inputPair v) := by
  intro j
  have prev := Nat.lt_of_succ_lt hi
  have emit := rise.emit schedule
  have r := rise.loaded
  exact ⟨⟨layout,high,stop,rep,full,schedule.ctx prev,schedule.ctx hi,emit.follows,
    schedule.value prev,schedule.value hi⟩,
    ⟨r.start,r.num,r.den,r.index,r.cut,r.flag,r.cols,emit.exactPair,emit.mode⟩,
    fun split cap => emit.args split cap j.afterCache,rfl,emit.successor⟩

/-- The caller can spill or reuse 205, 217 and 218 before entry. No
assumptions are imposed on the old control word or the old cache. -/
theorem from_rise (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (schedule : Schedule (gsLengthSq A) seed fs b)
    (rise : SpineRise.Result d seed fs (i+1) hi v)
    (xs : Rows fs[i+1].remaining) (layout : LayerCache.Layout g F m n)
    (high : 265 ≤ ch) (stop : ch+xs.length*fs[i+1].remaining ≤ F)
    (sources : Sources (ofRise X y D A t g F ch seed fs i hi xs) s.mem)
    (record : ∀ r, 170 ≤ r → r < 180 → s.mem r = v r)
    (tail : Guest.Clean F s.mem) (live : s.halted = false)
    (site : At P s.pc (program s.pc)) :
    let j := ofRise X y D A t g F ch seed fs i hi xs
    ∃ (ok : Valid j) (z : State) (k : ℕ), Execution ok P s z k ∧ Local P s z (price ok s.pc) ∧
      z.pc = s.pc+1082 ∧ Handoff ok z.mem ∧
      (∀ split cap, arguments v split cap j.afterCache = j.args) ∧
      SpineRise.inputPair z.mem = NextNorm.pack j.cur.variance ∧
      SpineRise.targetPair z.mem = SpineRise.target j.prior n j.parent.result.index ∧
      SpineRise.ratio (SpineRise.targetPair z.mem) = goalSq j.parent ∧
      markBits z.mem = j.marks.bits := by
  intro j
  obtain ⟨ok,r,args,raw,_⟩ := from_record rep full schedule rise xs layout high stop
  obtain ⟨z,k,e⟩ := execute ok ⟨sources,r.keep record,tail,live⟩ site
  have out := e.handoff
  exact ⟨ok,z,k,e,e.localRun,e.pc,out,args,out.record.pair.trans raw,out.record.margin,
    out.meaning.margin.2.2,out.mark_length⟩

variable {j : Job m n} {ok : Valid j} {k : ℕ} {z : State}

/-- Older spine storage is protected even though its cursor registers
can be overwritten. The top may coincide with the incoming frontier. -/
theorem Preserved.spine {u : Memory} (h : Preserved ok v u) (lo : 257 ≤ d)
    (endp : SpineRAM.top d fs.length ≤ j.free) (old : SpineRAM.Stored v d seed fs) :
    SpineRAM.Stored u d seed fs := by
  intro a ha r
  have lt : r.val < 6 := r.isLt.trans_eq (SpineRAM.record_length ..)
  unfold SpineRAM.top at endp
  exact (h.prior _ (by unfold SpineRAM.top;omega) (by unfold SpineRAM.top;omega)).trans (old a ha r)

/-- A single endpoint, fuel and frame work with arbitrary surrounding
code, even when the continuation would jump back into this image. -/
theorem placed (ok : Valid j) (input : Input j s) :
    ∃ z k W, Handoff ok z.mem ∧ z.pc = s.pc+1082 ∧
      Runs W text s.mem (ticks j k) (writes ok) (fun v => v = z.mem ∧ Handoff ok v) ∧
      PrefixIn text s.mem (ticks j k) (writes ok) ∧ SameOutside (writes ok) s.mem z.mem ∧
      ∀ P, At P s.pc (program s.pc) →
        Local P s z (price ok s.pc) ∧ run P (ticks j k) s = PMF.pure z ∧
        ∀ r ≤ ticks j k, ∀ u ∈ (run P r s).support, Preserved ok s.mem u.mem := by
  obtain ⟨z,k,e⟩ := execute ok input (EndLeaf.short_at _ _)
  obtain ⟨w,pay⟩ := e.paid
  refine ⟨z,k,w,e.handoff,e.pc,pay.toReturn.runs le_rfl ⟨rfl,e.handoff⟩,
    pay.written,pay.frame,?_⟩
  intro host site
  have span := pay.placed host site _ le_rfl
  have wr := pay.written host s rfl input.live site
  exact ⟨⟨⟨_,pay.count,span.run⟩,pay.cost,pay.live⟩,span.run,
    fun r hr u hu => preserved ok input (wr.frame r hr u hu)⟩

#print axioms ofRise
#print axioms from_record
#print axioms from_rise
#print axioms Preserved.spine
#print axioms placed

end CVPRelease.AuxEntry
