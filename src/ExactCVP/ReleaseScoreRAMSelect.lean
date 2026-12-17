import ExactCVP.ReleaseScoreRAMMinSteps

/-! # The composed table writer and first-minimum consumer -/

namespace CVPRelease.ScoreRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog loopLog_length)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {W : Window} {s y : Memory} {p q r out m n u w : ℕ}
  {X : IntTable m n} {v : Fin m → ℤ} {Z : IntTable u n}

theorem mem_selectWrites {a out u : ℕ} :
    a ∈ selectWrites out u ↔ ((20 ≤ a ∧ a < 38) ∨ a = 202 ∨ a = 220 ∨ a = 256) ∨
      (out ≤ a ∧ a < out + u) := by
  rw [selectWrites, Finset.mem_union, mem_tableWrites, mem_minWrites]
  omega

/-- The two cursors stay at their respective ends. An ID remains
distinguishable from an equal row at a later position. -/
structure Selected (p q r out w : ℕ) (X : IntTable m n) (v : Fin m → ℤ) (Z : IntTable u n)
    (s : Memory) : Prop where
  input : TableInput p q r out X v Z s
  values : RowAt s out (scores X v Z)
  bound : ∀ i : Fin u, bits (s (out+i.val)) ≤ scoreWidth w m n
  endpoints : Cursor r out n 0 u s
  winner : ∃ i, Best (scores X v Z) u i ∧ s 33 = (i.val : ℤ) ∧ s 220 = scores X v Z i
  done : s 34 = 0
  control : s ctl = 1

theorem select_exact (hu : 0 < u) (lay : TableLayout W p q r out m n u)
    (h : TableInput p q r out X v Z s)
    (hx : FitsTable w X) (hv : Fits w v) (hz : FitsTable w Z)
    (wide : scoreWidth w m n + 1 ≤ (W.env 0).width) :
    ∃ b, ExactRun W selectText s b (selectTicks u m n) (selectWrites out u) ∧
      Selected p q r out w X v Z b := by
  obtain ⟨a, path, written⟩ := table_exact lay h hx hv hz (Nat.le_of_succ_le wide)
  have res : Resident out (scores X v Z) a :=
    ⟨written.input.args.count, written.input.args.dest, written.values⟩
  have fit : Fits (scoreWidth w m n) (scores X v Z) := fun i => score_bits hx hv (hz i)
  obtain ⟨b, scan, tr, control⟩ := min_exact hu lay.outHigh lay.outEnd res fit wide
  have full : ExactRun W selectText s b (selectTicks u m n) (selectWrites out u) :=
    (path.toExactRun.enlarge Finset.subset_union_left).seq (scan.enlarge Finset.subset_union_right)
  have read (a : ℕ) (ha : 210 ≤ a) (hb : a ≤ 216) : b a = s a :=
    full.frame _ (by have := lay.outHigh; rw [mem_selectWrites]; omega)
  have inputs : TableInput p q r out X v Z b := by
    refine ⟨⟨⟨(read 210 (by decide) (by decide)).trans h.args.rows,
      (read 211 (by decide) (by decide)).trans h.args.cols,
      (read 212 (by decide) (by decide)).trans h.args.matrix,
      (read 213 (by decide) (by decide)).trans h.args.target,
      (read 214 (by decide) (by decide)).trans h.args.coeff⟩,
      tr.resident.count, tr.resident.base⟩, ?_, ?_, ?_⟩
    · have := lay.xHigh
      exact fun i j => (scan.frame _ (by rw [mem_minWrites]; omega)).trans (written.input.xs i j)
    · have := lay.vHigh
      exact fun i => (scan.frame _ (by rw [mem_minWrites]; omega)).trans (written.input.vs i)
    · have := lay.zHigh
      exact fun i j => (scan.frame _ (by rw [mem_minWrites]; omega)).trans (written.input.zs i j)
  refine ⟨b, full, inputs, tr.resident.data, ?_, ?_, tr.winner, by simpa using tr.count, control⟩
  · intro i
    rw [tr.resident.data i]
    exact fit i
  · exact ⟨(scan.frame 25 (by decide)).trans written.endpoints.one,
      (scan.frame 28 (by decide)).trans written.endpoints.ptr,
      (scan.frame 30 (by decide)).trans written.endpoints.count,
      (scan.frame 31 (by decide)).trans written.endpoints.dest⟩

/-- Score and select from the coefficient table alone, preserving all scores. -/
theorem select_run (hu : 0 < u) (lay : TableLayout W p q r out m n u)
    (h : TableInput p q r out X v Z s)
    (hx : FitsTable w X) (hv : Fits w v) (hz : FitsTable w Z)
    (wide : scoreWidth w m n + 1 ≤ (W.env 0).width) :
    Runs W selectText s (selectTicks u m n) (selectWrites out u) (Selected p q r out w X v Z) := by
  obtain ⟨_, path, result⟩ := select_exact hu lay h hx hv hz wide
  exact path.runs result

theorem select_placed (hu : 0 < u) (lay : TableLayout W p q r out m n u)
    (h : TableInput p q r out X v Z s)
    (hx : FitsTable w X) (hv : Fits w v) (hz : FitsTable w Z)
    (wide : scoreWidth w m n + 1 ≤ (W.env 0).width)
    (P : Program) (a : State) (mem : a.mem = s) (live : a.halted = false)
    (code : At P a.pc (selectProgram a.pc)) (L : ℕ) (limit : a.pc + 63 ≤ L) :
    ∃ b : State, b.pc = a.pc + 63 ∧ b.halted = false ∧ Selected p q r out w X v Z b.mem ∧
      Span W L P a b (selectTicks u m n) ∧ b.time ≤ a.time + W.unit L * selectTicks u m n ∧
      WritePrefix P a (selectTicks u m n) (selectWrites out u) ∧
      ∀ k ≤ selectTicks u m n, ∀ c ∈ (run P k a).support, SameOutside (selectWrites out u) s c.mem := by
  obtain ⟨_, path, result⟩ := select_exact hu lay h hx hv hz wide
  exact path.placed (post := Selected p q r out w X v Z) result P a mem live code L limit

#print axioms select_run
#print axioms select_placed

end CVPRelease.ScoreRAM
