import ExactCVP.ReleaseParityKeysAccess
import ExactCVP.ReleaseParityKeysBoundary

/-! # Signed ties, repeated occurrences and a dirty physical call -/

namespace CVPRelease.ParityKeys

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open Edge (RowAt TableAt Fits FitsTable ExactRun Log loopLog loopLog_length Observed)
open ScoreRAM (Traced)
open WinnerRAM (Bases)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount,
  addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

namespace Test

/-- The integer score here is the ordinary squared norm. -/
def basis : Spec.Basis 2 2 := 1

def rows : List (Spec.Coeff 2) :=
  [![-1,-2], ![0,-3], ![0,-1], ![-1,-1], ![0,1], ![-1,-1], ![1,2]]

def offsets : Fin 7 → ℕ := ![1,2,2,3,2,3,1]
def scores : Fin 7 → ℤ := ![5,9,1,2,1,2,5]

theorem metric (x : Spec.Coeff 2) :
    CVPBase.Distance.key basis 0 x = x 0 ^ 2 + x 1 ^ 2 := by
  norm_num [CVPBase.Distance.key, CVPBase.Distance.clear, CVPBase.Distance.denominator,
    basis, Fin.prod_univ_two, Fin.sum_univ_two, Matrix.one_apply]

theorem sample_keys : keys rows = offsets := by
  funext i
  change Fin 7 at i
  fin_cases i <;> decide

theorem sample_scores : WinnerClient.score basis 0 rows = scores := by
  funext i
  rw [WinnerClient.score, metric]
  change Fin 7 at i
  fin_cases i <;> decide

/-- A strict improvement from 9 to 1, two distinct tied vectors in each
of classes 1 and 2, and identical rows at IDs 3 and 5. -/
theorem sample_pairs : CleanList.selectIds basis 0 rows = [(4,2), (5,3), (6,0)] := by
  rw [← pairs_eq, sample_keys, sample_scores]
  decide

theorem coeff_fit : FitsTable 4 rows.get := by
  intro i j
  change Fin 7 at i
  fin_cases i <;> fin_cases j <;> decide

theorem score_fit : Fits 4 (WinnerClient.score basis 0 rows) := by
  rw [sample_scores]
  intro i
  change Fin 7 at i
  fin_cases i <;> decide

def bases := adjacent 258 7 2
def win := window 258 7 2 4

theorem layout : Layout win 258 bases rows.length 2 :=
  adjacent_layout (by decide) le_rfl

/-- Test setup writes only source data. Slot 272 starts the dirty key array. -/
noncomputable def data (m : Mem) : Mem :=
  let a := (((m.update 258 (-1)).update 259 (-2)).update 260 0).update 261 (-3)
  let b := (((a.update 262 0).update 263 (-1)).update 264 (-1)).update 265 (-1)
  let c := (((b.update 266 0).update 267 1).update 268 (-1)).update 269 (-1)
  let d := (((c.update 270 1).update 271 2).update 279 5).update 280 9
  (((((d.update 281 1).update 282 2).update 283 1).update 284 2).update 285 5)

/-- Only the nine input registers are installed on top of the source data. -/
noncomputable def entry (m : Mem) : Mem :=
  let a := ((((data m).update 202 2).update 210 7).update 211 272).update 212 279
  let b := (((a.update 213 286).update 214 290).update 215 294).update 216 298
  b.update 217 258

theorem untouched (m : Mem) (a : ℕ)
    (free : a < 202 ∨ 202 < a ∧ a < 210 ∨ 217 < a ∧ a < 258 ∨
      272 ≤ a ∧ a < 279 ∨ 286 ≤ a) : entry m a = m a := by
  have ne (j : ℕ) (h : j = 202 ∨ 210 ≤ j ∧ j ≤ 217 ∨
      258 ≤ j ∧ j < 272 ∨ 279 ≤ j ∧ j < 286) : a ≠ j := by omega
  simp [entry, data, Finsupp.update_apply, ne]

theorem input (m : Mem) : Input 258 bases rows (WinnerClient.score basis 0 rows) (entry m) := by
  rw [sample_scores]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> simp [entry, Finsupp.update_apply, rows, bases, adjacent, WinnerRAM.adjacent]
  · simp [entry, Finsupp.update_apply]
  · simp [entry, Finsupp.update_apply]
  · intro i j
    change Fin 7 at i
    fin_cases i <;> fin_cases j <;> norm_num [entry, data, Finsupp.update_apply] <;> rfl
  · intro i
    change Fin 7 at i
    fin_cases i <;> norm_num [entry, data, Finsupp.update_apply, bases, adjacent,
      WinnerRAM.adjacent, scores]

noncomputable def start (s : CPU) (pc : ℕ) : CPU :=
  { s with pc := pc, mem := entry s.mem, halted := false }

theorem unused {m v : Mem} (h : Selected (entry m) 258 bases basis 0 rows v) :
    v 286 = m 286 ∧ v 290 = m 290 ∧ v 294 = m 294 ∧ v 301 = m 301 := by
  have no : ∀ i, keys rows i ≠ 0 := by
    rw [sample_keys]
    intro i
    change Fin 7 at i
    fin_cases i <;> decide
  obtain ⟨a, b, c⟩ := h.result.saved.absent 0 (by decide) no
  have len : (Winners.ids (keys rows) (WinnerClient.score basis 0 rows)).length = 3 := by
    rw [sample_keys, sample_scores]
    decide
  have d := h.result.saved.tail 3 len.le (by decide)
  exact ⟨a.trans (untouched m 286 (by decide)), b.trans (untouched m 290 (by decide)),
    c.trans (untouched m 294 (by decide)), d.trans (untouched m 301 (by decide))⟩

/-- Arbitrary surrounding code, arbitrary entry scratch, and a tight code
limit. Tick 46 loads a negative odd word. Tick 67 stores the maximum key.
The three untouched entries are the absent even-even class. -/
theorem signed_placed (s : CPU) (before after : Prog) :
    let P := before ++ (program before.length ++ after)
    let e := start s before.length
    ∃ z k, Placed win 258 bases rows (WinnerClient.score basis 0 rows) (before.length+109) P e z k ∧
      execute P k e = PMF.pure z ∧ z.pc = before.length+109 ∧ z.halted = false ∧ k ≤ 745 ∧
      z.mem 220 = 3 ∧ WinnerRAM.readout bases z.mem = [2,3,0] ∧
      readPairs bases z.mem = [(4,2), (5,3), (6,0)] ∧
      (∀ y ∈ (execute P 46 e).support, Chunks.indirect y.mem P[y.pc]? = some (.read 269 (-1))) ∧
      (∀ y ∈ (execute P 67 e).support, Chunks.indirect y.mem P[y.pc]? = some (.write 277 3)) ∧
      z.mem 286 = s.mem 286 ∧ z.mem 290 = s.mem 290 ∧ z.mem 294 = s.mem 294 ∧
      z.mem 301 = s.mem 301 := by
  obtain ⟨z, k, r⟩ := placed (s := start s before.length) layout (input s.mem) coeff_fit score_fit
    rfl (splice before after) le_rfl
  have sel := r.result.selected
  have count := sel.count
  have view := sel.view
  rw [sample_pairs] at count view
  let i : Fin rows.length := ⟨5, by decide⟩
  have load := (r.load_at i 1).2
  have put := (r.store_at i).2
  rw [show loadTick i (1 : Fin 2) = 46 by rfl] at load
  rw [show storeTick 2 i = 67 by rfl] at put
  exact ⟨z, k, r, r.path.path, r.path.pc, r.path.live, r.path.bound, count, view,
    sel.pairs.trans sample_pairs, load, put, unused sel⟩

#print axioms coeff_fit
#print axioms score_fit
#print axioms layout
#print axioms unused
#print axioms metric
#print axioms sample_keys
#print axioms sample_scores
#print axioms sample_pairs
#print axioms untouched
#print axioms input
#print axioms signed_placed

end Test

end CVPRelease.ParityKeys
