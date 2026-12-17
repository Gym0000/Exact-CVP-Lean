import ExactCVP.ReleaseScoreRAMCost

/-! # Empty dimensions and empty tables -/

namespace CVPRelease.ScoreRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog loopLog_length)

variable {W : Window} {s : Memory} {p q r out m n u w : ℕ}

theorem no_rows {X : IntTable 0 n} {v : Fin 0 → ℤ} {z : Fin n → ℤ}
    (lay : Layout W p q r 0 n) (h : ScoreInput p q r X v z s) :
    Runs W scoreText s 8 scoreWrites (fun y => y 220 = 0) := by
  obtain ⟨a, init, ready⟩ := single_exact lay h
  obtain ⟨b, start, inv⟩ := start_exact lay ready
  have off : ¬ 0 < b 26 := by rw [inv.2.count]; simp
  have width : bits (b 26) ≤ (W.env 0).width := by rw [inv.2.count]; exact Nat.zero_le _
  have ctrl : ctl ∈ coreWrites := by decide
  have exit : ExactRun W (.whilePos 26 rowBody) b (b.update ctl 1) 3 coreWrites :=
    ⟨Steps.whileDone off lay.room width, (SameOutside.refl _ b).update ctrl 1,
      prefixIn_whileDone off ctrl⟩
  have path := init.toExactRun.seq ((start.toExactRun.seq exit).enlarge core_sub)
  apply path.runs
  have eq : ctl = 256 := rfl
  simp [Finsupp.update_apply, eq, inv.2.sum, tail_start]

theorem no_columns {X : IntTable m 0} {v : Fin m → ℤ} {z : Fin 0 → ℤ}
    (lay : Layout W p q r m 0) (h : ScoreInput p q r X v z s)
    (hv : Fits w v) (wide : scoreWidth w m 0 ≤ (W.env 0).width) :
    Runs W scoreText s (m*17+8) scoreWrites (fun y => y 220 = ∑ i, v i ^ 2) := by
  obtain ⟨_, path, res⟩ := score_exact lay h (fun _ i => Fin.elim0 i) hv
    (fun i => Fin.elim0 i) wide
  rw [show m*17+8 = scoreTicks m 0 by simpa using (score_rate m 0).1.symm]
  apply path.runs
  simp [res.value, score, square, dot]

/-- No inputs are indirectly accessed for an empty table. The previous
value of 220 is arbitrary and survives. -/
theorem empty_table {X : IntTable m n} {v : Fin m → ℤ} {Z : IntTable 0 n}
    (lay : TableLayout W p q r out m n 0) (h : TableInput p q r out X v Z s) :
    Runs W tableText s 7 (tableWrites out 0) (fun y =>
      y 28 = (r : ℤ) ∧ y 31 = (out : ℤ) ∧ y 30 = 0 ∧ y 220 = s 220) := by
  obtain ⟨a, init, keep, first⟩ := table_init lay h
  have count : a 30 = 0 := by simpa using first.cursor.count
  have off : ¬ 0 < a 30 := by omega
  have width : bits (a 30) ≤ (W.env 0).width := by rw [count]; exact Nat.zero_le _
  have exit : ExactRun W (.whilePos 30 tableBody) a (a.update ctl 1) 3 (tableWrites out 0) :=
    ⟨Steps.whileDone off lay.room width, (SameOutside.refl _ a).update (table_ctrl out 0) 1,
      prefixIn_whileDone off (table_ctrl out 0)⟩
  have path := (init.toExactRun.enlarge Finset.subset_union_left).seq exit
  apply path.runs
  have eq : ctl = 256 := rfl
  simp [eq, Finsupp.update_apply, count, keep, first.cursor.ptr, first.cursor.dest]

theorem zero_stride {X : IntTable m 0} {v : Fin m → ℤ} {Z : IntTable u 0}
    (lay : TableLayout W p q r out m 0 u) (h : TableInput p q r out X v Z s)
    (hv : Fits w v) (wide : scoreWidth w m 0 ≤ (W.env 0).width) :
    Runs W tableText s (tableTicks u m 0) (tableWrites out u) (fun y =>
      y 28 = (r : ℤ) ∧ y 31 = ((out+u : ℕ) : ℤ) ∧
      ∀ i : Fin u, y (out+i.val) = ∑ j, v j ^ 2) := by
  obtain ⟨_, path, result⟩ := table_exact lay h (fun _ j => Fin.elim0 j) hv
    (fun _ j => Fin.elim0 j) wide
  apply path.runs
  refine ⟨by simpa using result.endpoints.ptr, result.endpoints.dest, ?_⟩
  intro i
  simp [result.values i, scores, score, square, dot]

end CVPRelease.ScoreRAM
