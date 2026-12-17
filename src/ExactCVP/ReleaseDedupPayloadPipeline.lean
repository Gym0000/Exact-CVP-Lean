import ExactCVP.ReleaseDedupPayloadRun

/-! # The two consecutive gathers as observed in the caller's execution -/

namespace CVPRelease.DedupPayload

open LinftySVP.Algorithm
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, run → execute,
  addressBits → addrBits, bits → bitCount
open Split (IntTable)
open DistinctRows (Bases chosen Materialized workspace)
open Edge (TableAt FitsTable)
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open DistinctRows (gatherLog gatherTicks stored)

variable {W : Window} {B : Bases} {src dst r m w k : ℕ} {s v z : Mem}
  {X : IntTable r m} {Y : IntTable r 2}

/-- Starting at the first gather's entry, one event per physical tick.
Both logs read B.ids in forward order. The only intervening operations are
the five direct instructions of the adapter. -/
def suffixLog (B : Bases) (src dst : ℕ) (X : IntTable r m) (Y : IntTable r 2)
    (ys : List (Fin r)) : Edge.Log :=
  gatherLog B.source B.ids B.dest X ys ++ secondLog src B.ids dst Y ys

theorem suffix_length (B : Bases) (src dst : ℕ) (X : IntTable r m) (Y : IntTable r 2)
    (ys : List (Fin r)) :
    (suffixLog B src dst X Y ys).length = gatherTicks ys.length m + secondTicks ys.length := by
  rw [suffixLog, List.length_append, DistinctRows.gatherLog_length, secondLog_length]

theorem suffix_stores (B : Bases) (src dst : ℕ) (X : IntTable r m) (Y : IntTable r 2)
    (ys : List (Fin r)) :
    (suffixLog B src dst X Y ys).flatMap stored =
      (ys.map X).flatMap List.ofFn ++ (ys.map Y).flatMap List.ofFn := by
  rw [suffixLog, List.flatMap_append, DistinctRows.gatherLog_stored, secondLog_stored]

/-- Witness the actual first gather at offset 222 and the handoff at 248.
The log covers the entire remaining execution, up to return at 281.
Both outputs, the physical tick bound, time charge and write prefix refer
to this same execution. -/
theorem pipeline {P : Prog} {t : CPU} {L : ℕ} (lay : Layout W B src dst r m)
    (input : Input B src dst w X Y t.mem) (fit : FitsTable w X)
    (hw : DistinctRows.width r m w ≤ W.width) (wide : FitsTable (W.env 0).width Y)
    (live : t.halted = false) (code : AtPC P t.pc (program t.pc)) (limit : t.pc+281 ≤ L) :
    let ys := chosen w X
    let log := suffixLog B src dst X Y ys
    ∃ (b v z : CPU) (k : ℕ),
      execute P k t = PMF.pure b ∧ b.pc = t.pc+222 ∧
      DistinctRows.GatherInput B.source B.ids B.dest X ys b.mem ∧
      execute P (gatherTicks ys.length m) b = PMF.pure v ∧ v.pc = t.pc+248 ∧
      DistinctRows.Result t.mem B w X v.mem ∧
      Chunks.Follows P b log ∧
      log.flatMap stored = (TableRows.distinct (List.ofFn X)).flatMap List.ofFn ++
        (ys.map Y).flatMap List.ofFn ∧
      execute P (secondTicks ys.length) v = PMF.pure z ∧
      execute P (k+log.length) t = PMF.pure z ∧ z.pc = t.pc+281 ∧ z.halted = false ∧
      Result t.mem B src dst w X Y z.mem ∧
      k+log.length ≤ ticksFor r m w ys.length ∧
      z.time ≤ t.time + W.unit L * (k+log.length) ∧
      WritePrefix P t (k+log.length) (writes B dst r m ys.length) := by
  change AtPC P t.pc (codeAt ctl (lowered (.seq DistinctRows.distinctRows second)) t.pc) at code
  obtain ⟨_, b, v, i, j, _, _, _, before, start, ready, obs, _, first, row⟩ :=
    DistinctRows.pipeline (L := L) lay.rows ⟨input.args.rows, input.rows⟩ fit hw
      live code.first (by omega)
  have pc : v.pc = t.pc+248 := first.pc
  have code₂ : AtPC P v.pc (codeAt ctl (lowered second) v.pc) := first.pc.symm ▸ code.second
  have lim : v.pc+(lowered second).size ≤ L := by
    change v.pc+33 ≤ L
    omega
  obtain ⟨y, path, observed, post⟩ := handoff lay input fit wide row
  obtain ⟨z, lastPC, running, result, span, cost, write, _⟩ :=
    path.placed (post := Result t.mem B src dst w X Y) post P v rfl first.live code₂ L lim
  have last := observed P v rfl first.live code₂
  let ys := chosen w X
  have initial : execute P (i+j+gatherTicks ys.length m) t = PMF.pure v := by
    rw [Nat.add_assoc]
    exact first.path
  have gather : execute P (gatherTicks ys.length m) b = PMF.pure v := by
    rw [LinftySVP.Algorithm.run_add, before, PMF.pure_bind] at initial
    exact initial
  have follows : Chunks.Follows P b (suffixLog B src dst X Y ys) :=
    obs.append (by rw [DistinctRows.gatherLog_length]; exact gather) last
  have clocks : i+j+(suffixLog B src dst X Y ys).length =
      i+(j+gatherTicks ys.length m)+secondTicks ys.length := by
    rw [suffix_length]
    omega
  refine ⟨b, v, z, i+j, before, start, ready, gather, pc, row, follows, ?_,
    span.run, ?_, ?_, running, result, ?_, ?_, ?_⟩
  · rw [suffix_stores, DistinctRows.chosen_order fit]
  · rw [clocks, LinftySVP.Algorithm.run_add, first.path, PMF.pure_bind, span.run]
  · change z.pc = v.pc+33 at lastPC
    omega
  · rw [clocks]
    exact Nat.add_le_add_right first.bound _
  · rw [clocks, Nat.mul_add, ← Nat.add_assoc]
    exact cost.trans (Nat.add_le_add_right first.time _)
  · rw [clocks]
    exact writePrefix_append first.path
      (writePrefix_mono first.writes Finset.subset_union_left)
      (writePrefix_mono write Finset.subset_union_right)

#print axioms suffix_length
#print axioms suffix_stores
#print axioms pipeline

end CVPRelease.DedupPayload

