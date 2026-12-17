import ExactCVP.ReleaseWinnerRAMTables

namespace CVPRelease.WinnerRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount,
  addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

variable {W : Window} {B : Bases} {u K w k n a : ℕ}
variable {key : Fin u → ℕ} {score : Fin u → ℤ} {i : Fin u}
variable {m v z : Mem}

/-! # Zero rows, zero scores, dirty buffers and nonmonotone output -/

/-- No high address changes on empty input, even if the key space is nonempty. -/
theorem empty_run (lay : Layout W B 0 K) (args : Args m B 0) :
    Runs W winnerRAM m 19 (insert 220 regs)
      (fun v => v 220 = 0 ∧ readout B v = [] ∧ ∀ a, 256 < a → v a = m a) := by
  have h := winnerRAM_from_memory lay
    (show Raw m B 0 K 0 from ⟨args, by simp, by simp⟩) (Nat.zero_le _)
  have empty : Winners.ids (keysAt m B 0) (scoresAt m B 0) = [] := rfl
  rw [empty] at h
  refine h.mono ?_ le_rfl ?_
  · intro j hj
    simp only [writes, touched, mem_used, Finset.mem_union, mem_output, List.length_nil,
      mem_aux, mem_regs, Finset.mem_insert] at hj ⊢
    rcases hj with r | ((⟨i,_⟩ | ⟨i,_⟩) | ⟨i,_⟩) | r
    · exact .inr r
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · omega
  · intro v _ r
    have count := r.count
    have view := r.view
    rw [empty] at count view
    refine ⟨by simpa using count, view, ?_⟩
    intro j hj
    apply r.frame
    rw [empty]
    simp [writes, touched, mem_used, mem_regs, mem_output, mem_aux]
    omega

/-- At score width zero a repeated key can only tie. -/
theorem zero_width_run (lay : Layout W B u K) (h : Input B key score m)
    (fit : Fits K 0 key score) :
    Runs W winnerRAM m (ticks u) (writes B key (Winners.ids key score).length)
      (fun v => Result m B K key score v ∧ ∀ i, v (B.best+key i) = 0) := by
  apply (winnerRAM_run lay h fit (Nat.zero_le _)).result
  intro v _ r
  refine ⟨r, fun i => ?_⟩
  obtain ⟨d, _, _, _, _, best⟩ := r.ready.dict.lookup i
  have zero := Nat.size_le.mp (fit.width d.winner)
  change (score d.winner).natAbs < 2^0 at zero
  rw [best]
  omega

namespace Boundary

theorem empty_at_limit (args : Args m (adjacent 258 0 0) 0) :
    Runs (⟨258,258,0,by decide⟩ : Window) winnerRAM m 19 (insert 220 regs)
      (fun v => v 220 = 0 ∧ readout (adjacent 258 0 0) v = [] ∧ ∀ a, 256 < a → v a = m a) :=
  empty_run (adjacent_layout (by decide) (by decide)) args

/-- Three keys, two ties at the minimum and a strict improvement from +7 to -7.
The largest key uses the very last slot in a billion-entry range. -/
def sampleKeys : Fin 7 → ℕ := ![999999999, 0, 7, 0, 999999999, 7, 999999999]
def sampleScores : Fin 7 → ℤ := ![-7, 7, 0, -7, -7, 0, 6]
def sampleBases := adjacent 258 7 1000000000
def sampleWindow : Window := ⟨258,3000000279,3,by decide⟩

theorem sample_layout : Layout sampleWindow sampleBases 7 1000000000 :=
  adjacent_layout (by decide) (by decide)

theorem sample_ids : Winners.ids sampleKeys sampleScores = [3,2,0] := by decide

theorem sample_fit : Fits 1000000000 3 sampleKeys sampleScores := by
  constructor <;> decide

/-- Install exactly the descriptor and the two input arrays. In particular
the count, all scratch, all three tables and the full output are caller data. -/
noncomputable def install (m : Mem) : Mem :=
  let a := (((m.update 210 7).update 211 258).update 212 265).update 213 272
  let b := ((a.update 214 1000000272).update 215 2000000272).update 216 3000000272
  let c := (((b.update 258 999999999).update 259 0).update 260 7).update 261 0
  let d := ((c.update 262 999999999).update 263 7).update 264 999999999
  let e := (((d.update 265 (-7)).update 266 7).update 267 0).update 268 (-7)
  ((e.update 269 (-7)).update 270 0).update 271 6

theorem install_away (m : Mem) (a : ℕ) (away : a < 210 ∨ 216 < a ∧ a < 258 ∨ 272 ≤ a) :
    install m a = m a := by
  have ne (j : ℕ) (h : 210 ≤ j ∧ j ≤ 216 ∨ 258 ≤ j ∧ j < 272) : a ≠ j := by omega
  simp [install, Finsupp.update_apply, ne]

theorem sample_input (m : Mem) : Input sampleBases sampleKeys sampleScores (install m) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals try solve | simp [sampleBases, adjacent, install, Finsupp.update_apply]
  · intro i
    fin_cases i <;> simp [sampleBases, adjacent, install, Finsupp.update_apply, sampleKeys]
  · intro i
    fin_cases i <;> simp [sampleBases, adjacent, install, Finsupp.update_apply, sampleScores]

theorem sample_run (m : Mem) :
    Runs sampleWindow winnerRAM (install m) 502 (writes sampleBases sampleKeys 3)
      (fun v => v 220 = 3 ∧ WordsAt v 3000000272 [3,2,0] ∧
        v 273 = m 273 ∧ v 1000000273 = m 1000000273 ∧ v 2000000273 = m 2000000273 ∧
        ∀ j, 3 ≤ j → j < 7 → v (3000000272+j) = m (3000000272+j)) := by
  have run := winnerRAM_run sample_layout (sample_input m) sample_fit (by decide)
  rw [sample_ids] at run
  apply run.result
  intro v _ post
  have count := post.count
  have words := post.words
  have saved := post.saved
  rw [sample_ids] at count words saved
  have absent := saved.absent 1 (by decide) (by decide)
  refine ⟨count, words, absent.1.trans (install_away _ 273 (by decide)),
    absent.2.1.trans (install_away _ 1000000273 (by decide)),
    absent.2.2.trans (install_away _ 2000000273 (by decide)), ?_⟩
  intro j hj hu
  exact (saved.tail j hj hu).trans (install_away _ (3000000272+j) (by omega))

#print axioms empty_at_limit
#print axioms sample_ids
#print axioms sample_run
end Boundary

#print axioms empty_run
#print axioms zero_width_run

end CVPRelease.WinnerRAM
