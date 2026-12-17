import ExactCVP.ReleaseTrimRAMControlLog

/-! Even the reused minimum text has a complete chronological load log.
The two possible incumbent updates have the same three direct ticks. -/
namespace CVPRelease.TrimRAM
open LinftySVP.Algorithm.Structured (SameOutside Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun)
open Split (IntTable)
open LinftySVP.Algorithm (Memory bits addressBits Program State run bits_add_bound bits_mul_bound bits_sub_bound)
open Edge (Observed Log loopLog loopLog_length)
open Chunks (Access Follows indirect blockLog)
open LinftySVP.Algorithm.Structured (At fragment)
open RSA.Machine.Primitives

variable {W : Window} {s y : Memory} {c : Params} {u w k : ℕ} {f : Fin u → ℤ}

def nextMin (i : Fin (u-1)) : Fin u := ⟨u-(i.val+1), by omega⟩

def compareLog (c : Params) (f : Fin u → ℤ) (i : Fin (u-1)) : Log :=
  [none, none, some (.read (c.scores+(nextMin i).val) (f (nextMin i))), none, none,
    none, none, none]

def minimumLog (c : Params) (f : Fin u → ℤ) : Log :=
  if h : 0 < u then
    [none] ++ ([none, none, some (.read c.scores (f ⟨0,h⟩)), none] ++
      loopLog (compareLog c f) (u-1) le_rfl)
  else [none, none, none, none]

theorem minimumLog_length (c : Params) (f : Fin u → ℤ) :
    (minimumLog c f).length = minTicks u := by
  unfold minimumLog minTicks
  split
  · rw [List.length_append, List.length_append, loopLog_length (ticks := 8) (fun _ => rfl)]
    rfl
  · rfl

theorem improve_accesses (W : Window) (s : Memory) :
    Observed ScoreRAM.improve s [none, none, none] := by
  by_cases on : 0 < s 37
  · exact observe_on (r := r[37]) on
      (show Observed (block ScoreRAM.replaceOps) s [none,none] from
        Observed.ops _ (by simp [ScoreRAM.replaceOps, lower]) rfl)
  · exact observe_off (r := r[37]) on (skip_exact W s ScoreRAM.minWrites) (observe_skip _) rfl

theorem compare_accesses (l : Layout W c u w) (fit : Bounds c f w) (i : Fin (u-1))
    (h : ScoreRAM.Tracking c.scores f (i.val+1) s) :
    Observed ScoreRAM.minBody s (compareLog c f i) := by
  obtain ⟨j, _, id, val⟩ := h.winner
  obtain ⟨m, path, _⟩ := ScoreRAM.compare_exact (j := nextMin i) rfl i.isLt
    l.scoreHigh l.scoreEnd h id val fit.scores (by have := l.words; omega)
  have reads : Observed (block ScoreRAM.compareOps) s
      [none,none,some (.read (c.scores+(nextMin i).val) (f (nextMin i))), none,none] := by
    apply Observed.ops _ (by simp [ScoreRAM.compareOps, lower])
    have hi := l.scoreHigh
    have idx : (u : ℤ) - (i.val+1 : ℤ) = ((nextMin i).val : ℤ) := by
      unfold nextMin
      simp only
      omega
    have eff : ((c.scores : ℤ)+(nextMin i).val).toNat = c.scores+(nextMin i).val := by omega
    have ne35 : c.scores+(nextMin i).val ≠ 35 := by omega
    have ne36 : c.scores+(nextMin i).val ≠ 36 := by omega
    simp [ScoreRAM.compareOps, blockLog, lower, Op.instruction, Op.eval, indirect,
      Finsupp.update_apply, h.resident.count, h.resident.base, h.count, idx, eff, ne35, ne36,
      h.resident.data (nextMin i)]
  exact reads.seq path rfl (improve_accesses W m)

theorem minimum_accesses (l : Layout W c u w) (h : Input c f s) (fit : Bounds c f w) :
    Observed minimumText s (minimumLog c f) := by
  have count := h.resident.count
  unfold minimumLog
  split
  next pos =>
    apply observe_on (r := r[215]) (by change 0 < s 215; omega)
    have wide : w+1 ≤ (W.env 0).width := by have := l.words; omega
    obtain ⟨m, path, start⟩ := ScoreRAM.min_init_exact pos l.scoreHigh l.scoreEnd
      h.resident fit.scores wide
    have init : Observed (block ScoreRAM.minInit) s
        [none, none, some (.read c.scores (f ⟨0,pos⟩)), none] := by
      apply Observed.ops _ (by simp [ScoreRAM.minInit, lower])
      have hi := l.scoreHigh
      have ne32 : c.scores ≠ 32 := by omega
      have ne33 : c.scores ≠ 33 := by omega
      have data : s c.scores = f ⟨0,pos⟩ := h.resident.data ⟨0,pos⟩
      simp [ScoreRAM.minInit, blockLog, lower, Op.instruction, Op.eval, indirect,
        Finsupp.update_apply, h.resident.base, ne32, ne33, data]
    exact init.seq path rfl (Observed.countdown (reg := r[34]) (I := ScoreRAM.Tracking c.scores f)
      (ticks := 8) (f := compareLog c f) (fun _ => rfl)
      (fun _ _ inv => inv.count) (fun _ _ inv => inv.control l.scoreHigh)
      (fun _ _ lt inv => ScoreRAM.min_step l.scoreHigh l.scoreEnd fit.scores wide lt inv)
      (fun i _ inv => compare_accesses l fit i inv) start)
  next empty =>
    have off : ¬ 0 < s 215 := by omega
    exact observe_off (r := r[215]) off
      (zero_exact (r := r[220]) l.room (by decide : 220 ∈ ScoreRAM.minWrites))
      (observe_zero _ _) rfl

#print axioms minimum_accesses
end CVPRelease.TrimRAM
