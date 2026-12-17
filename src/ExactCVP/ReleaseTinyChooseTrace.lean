import ExactCVP.ReleaseTinyChooseContract

/-!
# Indirect accesses of the placed selector

The comparison loop reads one cache entry per iteration, including when
the previous score is zero. Its two direct branches have the same length.
The score writer's trace gives the source words, stores and intervening ticks.
-/

namespace CVPRelease.TinyChoose

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Log Observed loopLog Fits)
open Chunks (indirect blockLog)
open ScoreRAM (improve replaceOps minInit minText minWrites compareOps scores
  scoreWidth tableLog tableTicks minTicks)
open ShortestRAM (nextID reads reads_append)

variable {m n k p q a out w : ℕ} {s : LinftySVP.Algorithm.Memory} {W : Window}
  {X : IntTable m n} {y : Fin m → ℤ} {Z : IntTable k n} {f : Fin k → ℤ}

/-- After the comparison, either copy the two incumbent words or take
the exit transfer. Neither side accesses memory indirectly. -/
theorem improve_observed (s : LinftySVP.Algorithm.Memory) :
    Observed improve s [none, none, none] := by
  intro P x mem live code
  obtain ⟨test, _, skip, replace⟩ := LinftySVP.Algorithm.Structured.Returning.if_parts code
  rw [bank_address_zero] at test
  let v := testState 37 (x.pc+0+3) x
  have first : LinftySVP.Algorithm.run P 1 x = PMF.pure v := test_run live test
  refine (Chunks.Follows.jump test).append (r := [none, none]) first ?_
  by_cases pos : 0 < s 37
  · have pc : v.pc = x.pc+0+3 := by
      simp [v, LinftySVP.Algorithm.Structured.testState_pc, mem, pos]
    have obs : Observed (block replaceOps) s [none, none] :=
      Observed.ops _ (by simp [replaceOps, Named.Op.lower]) rfl
    exact obs P v mem rfl (by rw [pc]; exact replace)
  · have pc : v.pc = x.pc+1 := by
      simp [v, LinftySVP.Algorithm.Structured.testState_pc, mem, pos]
    exact Chunks.Follows.transfer (target := x.pc+0+3+2) rfl (by rw [pc]; exact skip)

def compareLog (out : ℕ) (f : Fin k → ℤ) (j : Fin (k-1)) : Log :=
  [none, none, some (.read (out+(nextID j).val) (f (nextID j))), none, none, none, none, none]

def minLog (out : ℕ) (pos : 0 < k) (f : Fin k → ℤ) : Log :=
  [none, none, some (.read out (f ⟨0,pos⟩)), none] ++ loopLog (compareLog out f) (k-1) le_rfl

theorem min_observed (pos : 0 < k) (high : 258 ≤ out) (top : out+k ≤ W.hi)
    (h : ScoreRAM.Resident out f s) (fit : Fits w f) (wide : w+1 ≤ (W.env 0).width) :
    Observed minText s (minLog out pos f) := by
  obtain ⟨u, init, start⟩ := ScoreRAM.min_init_exact pos high top h fit wide
  have first : Observed (block minInit) s [none, none, some (.read out (f ⟨0,pos⟩)), none] := by
    apply Observed.ops _ (by simp [minInit, Named.Op.lower])
    have head : s out = f ⟨0,pos⟩ := h.data ⟨0,pos⟩
    simp [minInit, blockLog, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, indirect, Finsupp.update_apply,
      h.base, show out ≠ 32 by omega, show out ≠ 33 by omega, head]
  refine first.seq init rfl ?_
  apply Observed.countdown (I := ScoreRAM.Tracking out f) (E := minWrites) (ticks := 8)
    (W := W) (fun _ => rfl) (fun _ _ inv => inv.count) (fun _ _ inv => inv.control high)
    (fun _ _ hj inv => ScoreRAM.min_step high top fit wide hj inv) _ start
  intro j b inv
  let i := nextID j
  obtain ⟨_, _, idx, val⟩ := inv.winner
  obtain ⟨v, read, _⟩ := ScoreRAM.compare_exact (j := i) rfl j.isLt high top inv idx val fit wide
  have readLog : Observed (block compareOps) b
      [none, none, some (.read (out+i.val) (f i)), none, none] := by
    have diff : (k : ℤ) - (j.val+1 : ℤ) = (i.val : ℤ) := by dsimp [i, nextID]; omega
    have eff : ((out : ℤ)+i.val).toNat = out+i.val := by omega
    apply Observed.ops _ (by simp [compareOps, Named.Op.lower])
    simp [compareOps, blockLog, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, indirect, Finsupp.update_apply,
      inv.resident.base, inv.resident.count, inv.count, diff, eff,
      show out+i.val ≠ 35 by omega, show out+i.val ≠ 36 by omega, inv.resident.data i]
  exact readLog.seq read rfl (improve_observed v)

noncomputable def accessLog (p q a out : ℕ) (X : IntTable m n) (y : Fin m → ℤ)
    (Z : IntTable k n) (pos : 0 < k) : Log :=
  ([none, none, none, none, none] ++
    (tableLog p q a out X y Z ++ minLog out pos (scores X y Z))) ++ [none, none, none]

theorem table_length (p q a out : ℕ) (X : IntTable m n) (y : Fin m → ℤ) (Z : IntTable k n) :
    (tableLog p q a out X y Z).length = tableTicks k m n := by
  rw [tableLog, List.length_append, Edge.loopLog_length (fun _ => ScoreRAM.cellLog_length ..)]
  rfl

theorem min_length (out : ℕ) (pos : 0 < k) (f : Fin k → ℤ) :
    (minLog out pos f).length = minTicks k := by
  rw [minLog, List.length_append, Edge.loopLog_length (ticks := 8) (fun _ => rfl)]
  rfl

theorem access_length (p q a out : ℕ) (X : IntTable m n) (y : Fin m → ℤ)
    (Z : IntTable k n) (pos : 0 < k) :
    (accessLog p q a out X y Z pos).length = ticks m n k := by
  simp only [accessLog, List.length_append, table_length, min_length]
  rfl

/-- All tick observations are about the instructions of the host program. -/
theorem observed (pos : 0 < k) (l : Layout p q a out m n k) (top : out+k ≤ W.hi)
    (h : Handoff p q a out X y Z s) (hw : measured s p q a m n k ≤ w)
    (wide : scoreWidth w m n + 1 ≤ (W.env 0).width) :
    Observed text s (accessLog p q a out X y Z pos) := by
  have lay := l.scoring top
  obtain ⟨hx, hy, hz⟩ := h.fits hw
  obtain ⟨v, adapt, ready⟩ := adapt_exact pos l top h
  obtain ⟨u, select, _⟩ := ScoreRAM.select_exact pos lay ready hx hy hz wide
  obtain ⟨b, fill, written⟩ :=
    ScoreRAM.table_exact lay ready hx hy hz (Nat.le_of_succ_le wide)
  have cached : ScoreRAM.Resident out (scores X y Z) b :=
    ⟨written.input.args.count, written.input.args.dest, written.values⟩
  have fit : Fits (scoreWidth w m n) (scores X y Z) := fun i => ScoreRAM.score_bits hx hy (hz i)
  have scan := min_observed pos l.high top cached fit wide
  have body := fill.accesses.seq fill.toExactRun fill.length scan
  have beginObs : Observed (block adaptOps) s [none, none, none, none, none] :=
    Observed.ops _ (by simp [adaptOps, Named.Op.lower]) rfl
  have endObs : Observed (block publishOps) u [none, none, none] :=
    Observed.ops _ (by simp [publishOps, Named.Op.lower]) rfl
  refine (beginObs.seq adapt rfl body).seq
    (adapt.seq (select.enlarge Finset.subset_union_left)) ?_ endObs
  rw [List.length_append, List.length_append, table_length, min_length]
  rfl

theorem min_reads (out : ℕ) (pos : 0 < k) (f : Fin k → ℤ) :
    reads (minLog out pos f) = List.ofFn (fun i : Fin k => (out+i.val, f i)) := by
  rw [← ShortestRAM.scan_reads out pos f, minLog, ShortestRAM.scanLog, reads_append,
    reads_append, ShortestRAM.loop_reads (fun j : Fin (k-1) =>
      (out+(nextID j).val, f (nextID j))) (fun _ => rfl),
    ShortestRAM.loop_reads (fun j : Fin (k-1) =>
      (out+(nextID j).val, f (nextID j))) (fun _ => rfl)]

/-- The cache is written in full before the first read. Each row gives
one store and then one cache load, in the same increasing order. -/
theorem access_order (p q a out : ℕ) (X : IntTable m n) (y : Fin m → ℤ)
    (Z : IntTable k n) (pos : 0 < k) :
    let entries := List.ofFn (fun i : Fin k => (out+i.val, scores X y Z i))
    ScoreRAM.stores (accessLog p q a out X y Z pos) = entries ∧
    reads (accessLog p q a out X y Z pos) = reads (tableLog p q a out X y Z) ++ entries := by
  have no : ScoreRAM.stores (minLog out pos (scores X y Z)) = [] := by
    rw [minLog, ScoreRAM.stores_append, ScoreRAM.no_loop_stores (fun _ => rfl)]
    rfl
  intro entries
  constructor
  · rw [accessLog, ScoreRAM.stores_append, ScoreRAM.stores_append, ScoreRAM.stores_append,
      ScoreRAM.table_order, no, List.append_nil]
    exact List.append_nil entries
  · rw [accessLog, reads_append, reads_append, reads_append, min_reads]
    exact List.append_nil _

#print axioms improve_observed
#print axioms min_observed
#print axioms table_length
#print axioms min_length
#print axioms min_reads
#print axioms observed
#print axioms access_length
#print axioms access_order

end CVPRelease.TinyChoose
