import ExactCVP.ReleaseRepresentPhase

/-! # The five successive physical fragments

The states are the actual returns into the next piece of code. The scoring
and gathering traces describe indirect transfers in the caller's execution.
-/

namespace CVPRelease.Represent

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Program → Prog, State → CPU, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open ScoreRAM (tableTicks tableText scores)
open DistinctRows (gather gatherTicks gatherLog stored)
open Chunks (Follows)

variable {m n w L : ℕ} {W : Window} {B : Bases} {X : IntTable m n}
  {V : Fin m → ℤ} {xs : List (Spec.Coeff n)} {s y z : CPU} {P : Prog}
  {A : Spec.Basis m n} {t : Fin m → ℚ} {e : ℤ}

noncomputable def scoreLog (B : Bases) (X : IntTable m n) (V : Fin m → ℤ)
    (xs : List (Spec.Coeff n)) :=
  ScoreRAM.tableLog B.matrix B.target B.source B.work.scores X V xs.get

noncomputable def copyLog (B : Bases) (X : IntTable m n) (V : Fin m → ℤ)
    (xs : List (Spec.Coeff n)) :=
  gatherLog B.source B.work.out B.dest xs.get (ids X V xs)

/-- The return from scoring at offset 44, the entry into parity at
offset 54 and the ID stream at offset 163, in the same execution. -/
structure Selection (W : Window) (L w : ℕ) (B : Bases) (X : IntTable m n)
    (V : Fin m → ℤ) (xs : List (Spec.Coeff n)) (P : Prog) (s y : CPU) (i : ℕ) : Prop where
  phase : Phase W L selectText P s y i (selectTicks xs.length m n)
    (selectWrites B xs (scores X V xs.get))
  trace : Follows P s (scoreLog B X V xs)
  stored : ScoreRAM.stores (scoreLog B X V xs) =
    List.ofFn (fun j => (B.work.scores+j.val, scores X V xs.get j))
  parts : ∃ a b j, i = tableTicks xs.length m n + (10+j) ∧
    Phase W L tableText P s a (tableTicks xs.length m n) (tableTicks xs.length m n)
      (ScoreRAM.tableWrites B.work.scores xs.length) ∧
    ScoreRAM.Written B.matrix B.target B.source B.work.scores w X V xs.get a.mem ∧
    Phase W L (block parityOps) P a b 10 10 parityRegs ∧
    ParityKeys.Input B.source B.work xs (scores X V xs.get) b.mem ∧
    Phase W L ParityKeys.text P b y j (ParityKeys.ticks xs.length n)
      (ParityKeys.writes B.work xs (scores X V xs.get)) ∧
    ParityKeys.Result b.mem B.source B.work xs (scores X V xs.get) y.mem
  picked : Picked B X V xs y.mem

theorem selection_placed (lay : Layout W B xs.length m n) (input : Input B X V xs s.mem)
    (fit : Fits w X V xs) (wide : ScoreRAM.scoreWidth w m n ≤ W.width)
    (live : s.halted = false) (code : AtPC P s.pc (codeAt ctl (lowered selectText) s.pc))
    (limit : s.pc+163 ≤ L) :
    ∃ y i, Selection W L w B X V xs P s y i := by
  change AtPC P s.pc (codeAt ctl (lowered (.seq tableText
    (.seq (block parityOps) ParityKeys.text))) s.pc) at code
  have hw : W.width ≤ (W.env 0).width := Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)
  obtain ⟨_, tr, written⟩ := ScoreRAM.table_exact lay.score input.table
    fit.matrix fit.target fit.rows (wide.trans hw)
  obtain ⟨a, first, rfl⟩ := phase_exact tr.toExactRun le_rfl live code.first
    (L := L) (by rw [ScoreRAM.table_size]; omega)
  have tail := first.next code
  have pc₁ := first.path.pc
  rw [ScoreRAM.table_size] at pc₁
  have extra := input.extra.after_score lay first.trace.frame
  obtain ⟨_, link, ready⟩ := parity_exact lay extra written
  obtain ⟨b, second, rfl⟩ := phase_exact link le_rfl first.path.live tail.first
    (L := L) (by change a.pc+10 ≤ L; omega)
  have pc₂ : b.pc = a.pc+10 := second.path.pc
  obtain ⟨y, j, third, r⟩ := phase_run
    (ParityKeys.run lay.parity ready (fit.coeff wide) (fit.scores wide)) second.path.live
    (second.next tail) (L := L) (by rw [ParityKeys.size]; omega)
  have span := first.join (second.join third first.path.live tail) live code
  exact ⟨y, _, span, tr.accesses P s rfl live code.first, ScoreRAM.table_order ..,
    ⟨a, b, j, rfl, first, written, second, ready, third, r⟩,
    picked_of_result lay extra (fit.scores wide) second.trace.frame r⟩

/-- At offset 169 the gather reads the paid ID stream, then copies the
signed payload. Its stores are in row-major order. -/
structure Copy (W : Window) (L : ℕ) (B : Bases) (X : IntTable m n)
    (V : Fin m → ℤ) (xs : List (Spec.Coeff n)) (P : Prog) (y z : CPU) : Prop where
  phase : Phase W L copyText P y z (copyTicks (ids X V xs).length n)
    (copyTicks (ids X V xs).length n) (copyWrites B (ids X V xs).length n)
  parts : ∃ b, Phase W L (block gatherOps) P y b 6 6 gatherRegs ∧
    Ready B X V xs b.mem ∧ Follows P b (copyLog B X V xs) ∧
    Phase W L gather P b z (gatherTicks (ids X V xs).length n)
      (gatherTicks (ids X V xs).length n) (DistinctRows.gatherWrites B.dest (ids X V xs).length n)
  ready : Ready B X V xs z.mem
  dense : DistinctRows.Materialized z.mem B.dest ((ids X V xs).map xs.get)

theorem copy_placed (lay : Layout W B xs.length m n) (h : Picked B X V xs y.mem)
    (hz : Edge.FitsTable W.width xs.get) (live : y.halted = false)
    (code : AtPC P y.pc (codeAt ctl (lowered copyText) y.pc)) (limit : y.pc+32 ≤ L) :
    ∃ z, Copy W L B X V xs P y z := by
  change AtPC P y.pc (codeAt ctl (lowered (.seq (block gatherOps) gather)) y.pc) at code
  obtain ⟨_, link, data⟩ := gather_setup_exact lay h
  obtain ⟨b, first, rfl⟩ := phase_exact link le_rfl live code.first
    (L := L) (by change y.pc+6 ≤ L; omega)
  have pc : b.pc = y.pc+6 := first.path.pc
  have gl := lay.gather (ids_le (X := X) (V := V) xs)
  have obs := DistinctRows.gather_accesses gl data lay.parity.win.out.count
    (ParityKeys.coeff_width hz) P b rfl first.path.live (first.next code)
  obtain ⟨_, tr, ready, dense⟩ := DistinctRows.gather_exact gl data lay.parity.win.out.count
    (ParityKeys.coeff_width hz)
  obtain ⟨z, last, rfl⟩ := phase_exact tr le_rfl first.path.live (first.next code)
    (L := L) (by change b.pc+26 ≤ L; omega)
  exact ⟨z, first.join last live code, ⟨b, first, data, obs, last⟩, ready, dense⟩

/-- Both traces, the physical handoff, the exact store values, and the
whole-program cost and prefix restriction hold together. -/
theorem pipeline (lay : Layout W B xs.length m n) (input : Input B X V xs s.mem)
    (fit : Fits w X V xs) (wide : ScoreRAM.scoreWidth w m n ≤ W.width)
    (scale : Scaled A t e X V) (live : s.halted = false)
    (code : AtPC P s.pc (program s.pc)) (limit : s.pc+195 ≤ L) :
    ∃ y z i, Selection W L w B X V xs P s y i ∧
      execute P i s = PMF.pure y ∧ y.pc = s.pc+163 ∧
      ParityKeys.readPairs B.work y.mem = CleanList.selectIds A t xs ∧
      Copy W L B X V xs P y z ∧
      (copyLog B X V xs).flatMap stored = (CleanList.representatives A t xs).flatMap List.ofFn ∧
      Placed W B A t X V xs L P s z (i+copyTicks (ids X V xs).length n) := by
  change AtPC P s.pc (codeAt ctl (lowered (.seq selectText copyText)) s.pc) at code
  obtain ⟨y, i, first⟩ := selection_placed lay input fit wide live code.first (L := L) (by omega)
  have pc : y.pc = s.pc+163 := first.phase.path.pc
  obtain ⟨z, last⟩ := copy_placed lay first.picked (fit.coeff wide) first.phase.path.live
    (first.phase.next code) (L := L) (by omega)
  have full := first.phase.join last.phase live code
  have out := output_of_copy lay input (fit.scores wide) first.phase.trace.frame first.picked
    last.phase.trace.frame last.ready last.dense
  obtain ⟨_, r⟩ := first.picked.selection
  refine ⟨y, z, i, first, first.phase.path.path, pc, r.pairs.trans (scale.pairs xs), last,
    ?_, full.path, out.result scale, fun j hj v hv =>
      preserved lay input (fit.scores wide) (full.path.prefixFrame j hj v hv)⟩
  rw [copyLog, DistinctRows.gatherLog_stored, scale.gather xs]

#print axioms selection_placed
#print axioms copy_placed
#print axioms pipeline

end CVPRelease.Represent
