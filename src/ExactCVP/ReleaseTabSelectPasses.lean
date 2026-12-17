import ExactCVP.ReleaseTabSelectSegment

/-! The two table passes with their actual access logs and exact durations. -/

namespace CVPRelease.TabSelect

open LinftySVP.Algorithm (Memory Program State run addressBits bits bits_mul_bound)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable TableAt RowAt)
open TableRows (distinct select score margin)

variable {W : Window} {B : Buffers} {c : Scalars} {p n u w k : ℕ}
  {s v : Memory} {X : IntTable p n} {y : Fin p → ℤ} {xs : List (Coeff n)}
  {A : Basis p n} {t : Fin p → ℚ} {qSq : ℚ}
variable {P : Program} {a : State} {L : ℕ}

theorem score_segment (l : Layout W B p n xs.length) (h : Routed B c X y xs a.mem)
    (fit : Bounds c X y xs w) (wide : width p n xs.length w ≤ W.width)
    (live : a.halted = false) (code : At P a.pc (ScoreRAM.tableProgram a.pc))
    (limit : a.pc+44 ≤ L) :
    let j := ScoreRAM.tableTicks (distinct xs).length p n
    ∃ v, Segment W L ScoreRAM.tableText P a v j j (ScoreRAM.tableWrites B.scores
      (distinct xs).length) ∧ Scored B c X y xs v.mem ∧
      Chunks.Follows P a (ScoreRAM.tableLog B.matrix B.target B.rows.dest B.scores X y
        (distinct xs).get) := by
  obtain ⟨m, tr, values⟩ := ScoreRAM.table_exact (l.score (distinct_le xs)) h.input
    fit.matrix fit.target fit.kept (score_wide wide)
  obtain ⟨v, path, same⟩ := segment_exact tr.toExactRun le_rfl live code limit
  refine ⟨v, path, ?_, tr.accesses P a rfl live code⟩
  rw [same]
  have hi := l.scoring.outHigh
  have keep (i : ℕ) (lo : 230 ≤ i) (up : i ≤ 239) : m i = a.mem i :=
    tr.frame _ (by rw [ScoreRAM.mem_tableWrites]; omega)
  exact ⟨⟨values.input, h.extra.keep keep,
    (tr.frame _ (by rw [ScoreRAM.mem_tableWrites]; omega)).trans h.len,
    (tr.frame _ (by rw [ScoreRAM.mem_tableWrites]; omega)).trans h.ids,
    (tr.frame _ (by rw [ScoreRAM.mem_tableWrites]; omega)).trans h.out⟩, values.values⟩

theorem filter_segment (l : Layout W B p n xs.length)
    (input : TrimRAM.Input (params B c xs.length) (ScoreRAM.scores X y (distinct xs).get) a.mem)
    (rows : TrimRAM.Rows B.rows.dest B.out (distinct xs).get a.mem)
    (fit : Bounds c X y xs w) (wide : width p n xs.length w ≤ W.width)
    (rep : Represents c X y A t qSq)
    (live : a.halted = false) (code : At P a.pc (TrimRAM.trimProgram a.pc))
    (limit : a.pc+83 ≤ L) :
    let f := ScoreRAM.scores X y (distinct xs).get
    let d := params B c xs.length
    ∃ z, Segment W L TrimRAM.trimText P a z (TrimRAM.ticks d f n)
      (filterBudget xs.length (distinct xs).length n)
      (filterWrites B (distinct xs).length n (answer c A t qSq xs).length) ∧
      Result B c X y A t qSq xs z.mem ∧
      Chunks.Follows P a (TrimRAM.trimLog d B.rows.dest B.out f (distinct xs).get) := by
  let d := params B c xs.length
  let f := ScoreRAM.scores X y (distinct xs).get
  have values : FitsTable (payload p n w) (distinct xs).get :=
    fun i j => (fit.kept i j).trans (by unfold payload; omega)
  have lay := l.trim c (distinct_le xs) wide
  obtain ⟨m, tr, out⟩ := TrimRAM.trim_exact lay input (fit.trim B) rows values
  have budget : TrimRAM.ticks d f n ≤ filterBudget xs.length (distinct xs).length n := by
    simpa only [d, TrimRAM.stepBound, exp_eq, filterBudget, digits_eq] using TrimRAM.tick_bound d f n
  have shape : TrimRAM.footprint d f B.out n =
      filterWrites B (distinct xs).length n (answer c A t qSq xs).length := by
    rw [TrimRAM.footprint, show (TrimRAM.selected d f).length = _ from answer_length rep B xs]
    rfl
  rw [show TrimRAM.footprint (params B c xs.length)
    (ScoreRAM.scores X y (distinct xs).get) B.out n = _ from shape] at tr
  obtain ⟨z, path, same⟩ := segment_exact tr budget live code limit
  exact ⟨z, path, by rw [same]; exact result_of_output rep out,
    TrimRAM.trim_accesses lay input (fit.trim B) rows values P a rfl live code⟩

#print axioms score_segment
#print axioms filter_segment

end CVPRelease.TabSelect
