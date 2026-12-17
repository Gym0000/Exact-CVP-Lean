import ExactCVP.ReleaseTabSelectPrepare

/-! Closed projected selection from the physically materialized distinct rows. -/

namespace CVPRelease.TabSelect

open LinftySVP.Algorithm (Memory Program State run addressBits bits bits_mul_bound)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable TableAt RowAt)
open TableRows (distinct select score margin)

variable {p n : ℕ}

/-- Specification only. The text computes the integer comparison directly. -/
def answer (c : Scalars) (A : Basis p n) (t : Fin p → ℚ) (qSq : ℚ)
    (xs : List (Coeff n)) :=
  select (score A t) (margin c.n₀ qSq) xs

/-- The output size in this footprint counts only words actually returned. -/
def filterWrites (B : Buffers) (k n r : ℕ) :=
  (TrimRAM.regs ∪ rg B.ids k) ∪ TrimRAM.gatherWrites B.out (r*n)

def residentWrites (B : Buffers) (k n r : ℕ) :=
  prepareWrites ∪ (ScoreRAM.tableWrites B.scores k ∪ (marginWrites ∪ filterWrites B k n r))

def filterBudget (u k n : ℕ) := (k+1)*(16*n + 5*digits u + 32)

def residentTicks (p n u k : ℕ) :=
  prepareTicks u + (ScoreRAM.tableTicks k p n + (7 + filterBudget u k n))

/-- The counter and both read-back operations refer to the same physical
prefix. The score table and distinct roots remain readable too. -/
structure Result (B : Buffers) (c : Scalars) (X : IntTable p n) (y : Fin p → ℤ)
    (A : Basis p n) (t : Fin p → ℚ) (qSq : ℚ) (xs : List (Coeff n)) (v : Memory) : Prop where
  physical : TrimRAM.Output (params B c xs.length) B.rows.dest B.out
    (ScoreRAM.scores X y (distinct xs).get) (distinct xs).get v
  read : TrimRAM.readRows n v = answer c A t qSq xs
  length : v 41 = ((answer c A t qSq xs).length : ℤ)
  dense : TableAt v B.out (answer c A t qSq xs).get
  active : v 215 = ((distinct xs).length : ℤ)
  exponent : v 200 = (xs.length.size : ℤ)
  cap : v 22 = ((2^xs.length.size : ℕ) : ℤ)
  slack : v 46 < 0
  ids : TrimRAM.readIDs v = (TrimRAM.survivors (params B c xs.length)
    (ScoreRAM.scores X y (distinct xs).get)).map Fin.val

variable {W : Window} {B : Buffers} {c : Scalars} {u w k : ℕ}
  {s v : Memory} {X : IntTable p n} {y : Fin p → ℤ} {xs : List (Coeff n)}
  {A : Basis p n} {t : Fin p → ℚ} {qSq : ℚ}

theorem answer_length (rep : Represents c X y A t qSq) (B : Buffers)
    (xs : List (Coeff n)) :
    (TrimRAM.selected (params B c xs.length) (ScoreRAM.scores X y (distinct xs).get)).length =
      (answer c A t qSq xs).length := by
  rw [answer, ← rep.selected B xs, List.length_map]

theorem result_of_output (rep : Represents c X y A t qSq)
    (out : TrimRAM.Output (params B c xs.length) B.rows.dest B.out
      (ScoreRAM.scores X y (distinct xs).get) (distinct xs).get v) :
    Result B c X y A t qSq xs v := by
  have eq : TrimRAM.readRows n v = answer c A t qSq xs := out.rows.trans (rep.selected B xs)
  have ready := out.index.ready
  refine ⟨out, eq, out.index.count.trans (by rw [answer_length rep]),
    TrimRAM.table_of_read out.input.dest eq, ready.input.resident.count,
    ready.input.a.trans (by rw [params_a]),
    ready.cap.trans (by rw [exp_eq]), ?_, out.ids.trans (by rw [selected_eq B c (distinct_le xs)])⟩
  rw [out.index.diff, sub_neg]
  exact Int.ofNat_lt.mpr (never_overflows B c (distinct_le xs) _)

/-- The actual returned lengths and the authoritative raw power are related
by the signed subtraction executed in the cutoff block. -/
theorem Result.returned (h : Result B c X y A t qSq xs v) :
    v 41 = v 46 + v 22 ∧ v 41 < v 22 ∧ v 201 = 0 ∧ v 202 = c.e ∧
      v 203 = c.cubic ∧ v 204 = c.q ∧ v 218 = (B.out : ℤ) := by
  have i := h.physical.index
  have a := i.ready.input
  refine ⟨?_, ?_, a.d, a.e, a.b, a.q, h.physical.input.dest⟩
  · rw [i.count, selected_eq B c (distinct_le xs), i.diff, i.ready.cap, sub_add_cancel]
  · rw [i.count, selected_eq B c (distinct_le xs), i.ready.cap]
    exact Int.ofNat_lt.mpr (never_overflows B c (distinct_le xs) _)

theorem Result.minimum (h : Result B c X y A t qSq xs v) (rep : Represents c X y A t qSq)
    (hne : distinct xs ≠ []) :
    (v 220 : ℚ) = (c.e : ℚ)^2 * score A t (CleanList.choose A t (distinct xs)) := by
  rw [h.physical.index.ready.low, TableRows.score_eq]
  exact (rep.trim B xs.length (distinct xs)).minimum_scaled hne

theorem filter_run (l : Layout W B p n xs.length)
    (input : TrimRAM.Input (params B c xs.length) (ScoreRAM.scores X y (distinct xs).get) s)
    (rows : TrimRAM.Rows B.rows.dest B.out (distinct xs).get s)
    (fit : Bounds c X y xs w) (wide : width p n xs.length w ≤ W.width)
    (rep : Represents c X y A t qSq) :
    Runs W TrimRAM.trimText s (filterBudget xs.length (distinct xs).length n)
      (filterWrites B (distinct xs).length n (answer c A t qSq xs).length)
      (Result B c X y A t qSq xs) := by
  have values : FitsTable (payload p n w) (distinct xs).get :=
    fun i j => (fit.kept i j).trans (by unfold payload; omega)
  have run := TrimRAM.trim_run (l.trim c (distinct_le xs) wide) input (fit.trim B) rows values
  apply run.mono
  · rw [TrimRAM.footprint, answer_length rep]
    exact Finset.Subset.refl _
  · simpa only [TrimRAM.stepBound, exp_eq, filterBudget, digits_eq] using
      TrimRAM.tick_bound (params B c xs.length) (ScoreRAM.scores X y (distinct xs).get) n
  · exact fun _ _ out => result_of_output rep out

/-- Entry for a caller that already has the dense last-occurrence table
and the count returned in 22. No score or threshold is a premise. -/
theorem resident_run (l : Layout W B p n xs.length) (h : Resident B c X y xs s)
    (fit : Bounds c X y xs w) (wide : width p n xs.length w ≤ W.width)
    (rep : Represents c X y A t qSq) :
    Runs W residentText s (residentTicks p n xs.length (distinct xs).length)
      (residentWrites B (distinct xs).length n (answer c A t qSq xs).length)
      (Result B c X y A t qSq xs) := by
  apply (prepare_run l h wide).seq
  intro _ _ routed
  apply (score_run l routed fit wide).seq
  intro _ _ scored
  apply (install_run l scored fit wide).seq
  rintro _ _ ⟨input, rows⟩
  exact filter_run l input rows fit wide rep

#print axioms answer
#print axioms result_of_output
#print axioms Result.returned
#print axioms Result.minimum
#print axioms filter_run
#print axioms resident_run

end CVPRelease.TabSelect
