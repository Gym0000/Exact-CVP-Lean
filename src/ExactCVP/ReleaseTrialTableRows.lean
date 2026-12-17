import ExactCVP.ReleaseTrialTableRate

/-! # The live arrays and movement rows at the table boundary -/
namespace CVPRelease.TrialTable
open LinftySVP.Algorithm (Memory State)
open LinftySVP.Algorithm.Structured (SameOutside)
open RSA.RAM.Lib (WordsAt)
open CVP.Parameters (Schedule cold hot)
open Spec (Basis Coeff)
open Greedy (Tapes replay)
open GridSwitch (upperBase next)
open GridArgs (height hotCount hotRows coldRows)
open TurnTable (Resident Preserved)

variable {m n X f T : ℕ} {A B : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {c : Schedule} {s : State} {v u : Memory}

/-- The whole stream lies below the first filtered array. Both row counts
are tied to the same physical base. -/
def Rows (B : Basis m n) (c : Schedule) (us : List (Coeff n)) (X : ℕ) (v : Memory) : Prop :=
  ∃ o, 258 ≤ o ∧ o + us.length*n ≤ X ∧ us.length = hotCount B c ∧
    GridArgs.Result c n (height B) o v ∧ Edge.TableAt v o us.get

theorem Rows.registers (h : Rows B c us X v) :
    GridArgs.Result c n (height B) (v 224).toNat v ∧
    258 ≤ (v 224).toNat ∧ (v 224).toNat + us.length*n ≤ X ∧
    Edge.TableAt v (v 224).toNat us.get := by
  obtain ⟨o,lo,hi,_,args,data⟩ := h
  rw [args.input.base, Int.toNat_natCast]
  exact ⟨args,lo,hi,data⟩

theorem Rows.samples (h : Rows B c us X v) : GridArgs.Samples B c us v := by
  obtain ⟨o,_,_,len,args,data⟩ := h
  apply args.samples
  rw [← len]
  apply List.ext_getElem (MoveStream.read_length ..)
  intro i _ hi
  rw [MoveStream.read_get _ _ _ _ _ hi]
  exact funext (data ⟨i,hi⟩)

/-- Every shorter physical read uses the original row addresses. -/
theorem Rows.prefixes (h : Rows B c us X v) :
    hotRows n v = ForestInput.prefixOf B (hot c n) 4 us ∧
    coldRows n v = ForestInput.prefixOf B (cold c n) 4 us ∧
    ∀ j ≤ us.length, MoveStream.read v n (v 224).toNat j = us.take j := by
  have sm := h.samples
  obtain ⟨hot,cold⟩ := sm.both h.registers.1.counters
  refine ⟨hot,cold,fun j hj => ?_⟩
  rw [sm.fullLength] at hj
  rw [← GridArgs.read_take v n _ hj, ← sm.whole]
  rfl

theorem Rows.keep (h : Rows B c us X v) (le : X ≤ f) (fr : Preserved f T v u) :
    Rows B c us X u := by
  obtain ⟨o,lo,hi,len,args,data⟩ := h
  have carry := fr.saved
  have r := args.input
  have q := args.counters
  refine ⟨o,lo,hi,len,⟨?_,?_⟩,FlagBank.table data lo (hi.trans le)
    (fun j hj lt => fr.earlier j (by omega) lt)⟩
  · exact ⟨(carry _ (by decide)).trans r.rank, (carry _ (by decide)).trans r.divisor,
      (carry _ (by decide)).trans r.level, (carry _ (by decide)).trans r.total,
      (carry _ (by decide)).trans r.base⟩
  · exact ⟨(carry _ (by decide)).trans q.upper, (carry _ (by decide)).trans q.lower,
      (carry _ (by decide)).trans q.tags, (carry _ (by decide)).trans q.hotTable,
      (carry _ (by decide)).trans q.coldTable, (carry _ (by decide)).trans q.trials,
      (carry _ (by decide)).trans q.forest, (carry _ (by decide)).trans q.shorter⟩

/-- Both original filter outputs, including their raw unreduced fractions. -/
structure Arrays (B : Basis m n) (c : Schedule) (X : ℕ) (v : Memory) : Prop where
  high : 258 ≤ X
  args : TurnTable.Inputs X (coldPairs B c).length (upperBase B c X)
    (hotPairs B c).length (copies c n) v
  coldWords : WordsAt v X (GridRAM.pack (coldPairs B c))
  hotWords : WordsAt v (upperBase B c X) (GridRAM.pack (hotPairs B c))

theorem Arrays.frontier (h : Arrays B c X v) : 258 ≤ next B c X :=
  h.high.trans (GridSwitch.nextBound B c X).1

theorem Arrays.resident (h : Arrays B c X v) :
    Resident v (next B c X) (total B c) X (coldPairs B c) ∧
    Resident v (next B c X) (total B c) (upperBase B c X) (hotPairs B c) := by
  obtain ⟨l,r⟩ := layout B c X
  have hi := h.high
  exact ⟨Resident.before h.coldWords (by omega) (by omega),
    Resident.before h.hotWords (by omega) r.le⟩

theorem Arrays.values (h : Arrays B c X v) :
    Positions.firstList v = (coldPairs B c).map GridSolve.decode ∧
    Positions.secondList v = (hotPairs B c).map GridSolve.decode ∧
    (v 125).toNat = copies c n := by
  rw [Positions.firstList, Positions.secondList, h.args.coldBase, h.args.cold, h.args.hotBase,
    h.args.hot, h.args.copies]
  simp only [Int.toNat_natCast]
  exact ⟨GridFilter.read_pack h.coldWords, GridFilter.read_pack h.hotWords, trivial⟩

theorem Arrays.keep (h : Arrays B c X v)
    (fr : SameOutside (TurnTable.writes (next B c X) (total B c)) v u) :
    Arrays B c X u := by
  have keep := (TurnTable.preserved h.frontier fr).saved
  have r := h.args
  exact ⟨h.high,⟨(keep _ (by decide)).trans r.coldBase, (keep _ (by decide)).trans r.cold,
    (keep _ (by decide)).trans r.hotBase, (keep _ (by decide)).trans r.hot,
    (keep _ (by decide)).trans r.copies⟩, h.resident.1.keep fr, h.resident.2.keep fr⟩

/-- Recover the stream from its original writes. The Gram pass, argument
initialization and both filters are included in the frame calculation. -/
theorem source (entry : Positions.Ready c A t x us s) :
    let B := (replay A x n).basis
    ∃ X, Arrays B c X s.mem ∧ Rows B c us X s.mem ∧ s.mem 212 = (next B c X : ℤ) := by
  intro B
  obtain ⟨v,X,ready,base,pass⟩ := entry.previous
  obtain ⟨a,f,r,u,initial,step,phys⟩ := ready.previous
  let o := CountGate.output A x a
  have lo : 258 ≤ o :=
    (show 258 ≤ a.free from ProjectRows.free_high initial.layout).trans initial.old
  have mid : f ≤ X := by
    have ptr := (phys.frame 212 (by decide)).trans step.pointer
    rw [base, Int.natCast_inj] at ptr
    rw [ptr, RawCache.dest, RawCache.base]
    omega
  have room : o + us.length*n ≤ f := initial.room
  have keep : FlagBank.Before f r.mem s.mem := fun i hi lt =>
    (pass.stable _ (.inr (.inr (.inl ⟨by omega,lt.trans_le mid⟩)))).trans
      ((phys.unchanged _ (by omega)).trans (step.old _ hi lt))
  have carry (i : ℕ) (j : i = 105 ∨ 220 ≤ i ∧ i ≤ 255) : s.mem i = v.mem i :=
    pass.stable i (j.imp_right Or.inl)
  have old := phys.result.input
  have args : GridArgs.Input c n (height B) o s.mem :=
    ⟨(carry _ (by decide)).trans old.rank, (carry _ (by decide)).trans old.divisor,
     (carry _ (by decide)).trans old.level, (carry _ (by decide)).trans old.total,
     (carry _ (by decide)).trans old.base⟩
  have len : s.mem 105 = (us.length:ℤ) :=
    (carry _ (by decide)).trans ((phys.frame _ (by decide)).trans
      ((step.saved 105 (by unfold MoveBank.tracked;decide)).trans initial.moveCount))
  exact ⟨X, ⟨by omega, ⟨pass.coldBase,pass.coldCount,pass.hotBase,pass.hotCount,pass.counters.trials⟩,
    pass.coldWords, pass.hotWords⟩, ⟨o,lo,room.trans mid,Int.natCast_inj.mp (len.symm.trans args.total),
    ⟨args,pass.counters⟩,FlagBank.table initial.moves lo room keep⟩, pass.cursor⟩

#print axioms Rows.registers
#print axioms Rows.samples
#print axioms Rows.prefixes
#print axioms Rows.keep
#print axioms Arrays.resident
#print axioms Arrays.values
#print axioms Arrays.keep
#print axioms source
end CVPRelease.TrialTable
