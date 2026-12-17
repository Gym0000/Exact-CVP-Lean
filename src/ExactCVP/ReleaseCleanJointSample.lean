import ExactCVP.ReleaseCleanJointSparse

/-! # Signed, noncanonical scale with strict improvements, ties and duplicates -/

namespace CVPRelease.CleanJoint

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU,
  run → execute, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open Spec (Basis Coeff)
open Represent (Bases Scaled ids ids_le)
open CleanList (representatives)
open TrimRAM (Params)
open Edge (ExactRun)

namespace Test

open Represent.Test (bases basis target rows expected X V fit scale)

def config (a d : ℕ) (b : ℤ) : Params := ⟨a, d, 6, b, 8, 329, 337⟩
def win (a d : ℕ) (b : ℤ) := window (config a d b) 258 8 1 2 3

theorem layout (a d : ℕ) (b : ℤ) : Layout (win a d b) bases (config a d b) 345 rows.length 1 2 :=
  adjacent_layout (c := config a d b) (p := 258) (by decide) le_rfl

/-- Load only the input data. The score and result buffers of both stages
and all three dictionaries retain their arbitrary prior contents. -/
noncomputable def entry (v : Mem) (a d : ℕ) (b : ℤ) : Mem :=
  let u := (((v.update 240 a).update 241 d).update 242 6).update 243 b
  Represent.Test.entry ((((u.update 244 8).update 245 329).update 246 337).update 247 345)

theorem input (v : Mem) (a d : ℕ) (b : ℤ) :
    Input bases (config a d b) 345 X V rows (entry v a d b) := by
  refine ⟨Represent.Test.input _, ?_⟩
  constructor <;> unfold entry <;> rw [Represent.Test.untouched _ _ (by decide)] <;>
    simp [Finsupp.update_apply, config]

theorem untouched (v : Mem) (a d : ℕ) (b : ℤ) (i : ℕ) (hi : 277 ≤ i) :
    entry v a d b i = v i := by
  unfold entry
  rw [Represent.Test.untouched _ _ (by omega)]
  have ne (r : ℕ) (h : r ≤ 247) : i ≠ r := by omega
  simp [Finsupp.update_apply, ne]

def compactScores : Fin expected.length → ℤ := ![36,36,81]

theorem scores : values X V expected = compactScores := by
  funext i
  change Fin 3 at i
  fin_cases i <;> norm_num [values, ScoreRAM.scores, ScoreRAM.score, ScoreRAM.square, ScoreRAM.dot,
    Fin.sum_univ_two, X, V, compactScores, expected] <;> decide

theorem checked (a d : ℕ) (b : ℤ) :
    answer (config a d b) basis target rows =
      (TrimRAM.selected (config a d b) compactScores).map expected.get := by
  rw [answer, Represent.Test.representatives, ← (metric (c := config a d b) scale
    (show 0 < (config a d b).q from by change (0 : ℤ) < 8; decide) expected).checked_eq, scores]

theorem raw (a d : ℕ) (b : ℤ) :
    (CleanList.trim basis target (margin (config a d b)) (representatives basis target rows)).length =
      (TrimRAM.survivors (config a d b) compactScores).length := by
  rw [Represent.Test.representatives, ← (metric (c := config a d b) scale
    (show 0 < (config a d b).q from by change (0 : ℤ) < 8; decide) expected).raw_length, scores]

variable {s z : CPU} {P : Prog} {k a d : ℕ} {b : ℤ}

/-- 2 precedes the equally good 5, 4 precedes the duplicate 6, and
1 precedes both 3 and 7. The last-occurrence order gives 2, 4, 1. -/
theorem handoff (h : Placed (win a d b) (s.pc+320) bases (config a d b) 345
    basis target X V rows P s z k) :
    z.mem 215 = 3 ∧ z.mem 220 = 36 ∧ WordsAt z.mem 305 [2,4,1] ∧
    WordsAt z.mem 313 [-1,0,1,-1,-2,0] ∧ WordsAt z.mem 329 [36,36,81] ∧
    z.mem 332 = s.mem 332 ∧ z.mem 340 = s.mem 340 := by
  have out := h.result.trimmed.physical
  have count := out.index.ready.input.resident.count
  have low := out.index.ready.low
  have scoresAt := out.index.ready.input.resident.data
  have dense := out.input.data
  rw [Represent.Test.representatives] at count low scoresAt dense
  rw [scores] at low scoresAt
  obtain ⟨y, first, keep⟩ := h.result.before
  have idsOld := first.result.words
  rw [Represent.Test.pairs] at idsOld
  refine ⟨count, low.trans (by decide), ?_, Edge.rowAt_iff_words.mp
    (Edge.tableAt_iff_flat.mp dense), Edge.rowAt_iff_words.mp scoresAt,
    h.result.kept.scoreTail 3 (by rw [Represent.Test.representatives]; decide) (by decide),
    h.result.kept.idTail 3 (by rw [Represent.Test.representatives]; decide) (by decide)⟩
  intro i
  have hold : z.mem (bases.work.out+i.val) = y (bases.work.out+i.val) := by
    apply keep
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    apply Finset.mem_union_right
    rw [WinnerRAM.mem_buffers]
    have hi : i.val < 3 := i.isLt
    exact .inr (by change _ ∧ _ < bases.work.out+8; omega)
  exact hold.trans (idsOld i)

theorem all_configs (v : Mem) (a d : ℕ) (b : ℤ) (mem : s.mem = entry v a d b)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) :
    ∃ z k, Placed (win a d b) (s.pc+320) bases (config a d b) 345 basis target X V rows P s z k := by
  have data : Input bases (config a d b) 345 X V rows s.mem := mem.symm ▸ input v a d b
  exact placed (layout a d b) data fit le_rfl scale (by change (0 : ℤ) < 8; decide)
    live code le_rfl

#print axioms layout
#print axioms input
#print axioms checked
#print axioms handoff
#print axioms all_configs

end Test

end CVPRelease.CleanJoint
