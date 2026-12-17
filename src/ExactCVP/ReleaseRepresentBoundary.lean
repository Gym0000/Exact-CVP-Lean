import ExactCVP.ReleaseRepresentPipeline

/-! # Empty inputs and zero dimensions -/

namespace CVPRelease.Represent

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem
open Split (IntTable)

variable {m n w j : ℕ} {W : Window} {B : Bases} {X : IntTable m n}
  {V : Fin m → ℤ} {s : Mem} {A : Spec.Basis m n} {t : Fin m → ℚ} {e : ℤ}

theorem empty_high (high : 256 < j) : j ∉ writes B X V [] := by
  have g : j ∉ copyWrites B (ids X V []).length n :=
    no_copyWrites high (by simp [show ids X V [] = [] from rfl])
  have pk : j ∉ ParityKeys.writes B.work ([] : List (Spec.Coeff n)) (ScoreRAM.scores X V [].get) := by
    have nil : Winners.ids (ParityKeys.keys ([] : List (Spec.Coeff n)))
        (ScoreRAM.scores X V [].get) = [] := rfl
    simp only [ParityKeys.writes, nil, List.length_nil, ParityKeys.mem_packWrites,
      WinnerRAM.writes, WinnerRAM.touched, WinnerRAM.mem_used, WinnerRAM.mem_output,
      Finset.mem_union, WinnerRAM.mem_aux, WinnerRAM.mem_regs, Fin.exists_fin_zero, false_or]
    omega
  rw [writes, Finset.mem_union, selectWrites, Finset.mem_union, Finset.mem_union]
  exact not_or.mpr ⟨not_or.mpr ⟨by rw [ScoreRAM.mem_tableWrites, List.length_nil]; omega,
    not_or.mpr ⟨no_parityRegs high, pk⟩⟩, g⟩

/-- All five fragments execute on the empty stream. No high cell is
writable, even at an intermediate tick. -/
theorem empty_run (lay : Layout W B 0 m n) (input : Input B X V [] s)
    (fit : Fits w X V []) (wide : ScoreRAM.scoreWidth w m n ≤ W.width)
    (scale : Scaled A t e X V) :
    Runs W text s 52 (writes B X V []) (fun v =>
      Result s B A t X V [] v ∧ v 22 = 0 ∧ v 220 = 0 ∧
      WinnerRAM.readout B.work v = [] ∧ List.ofFn (Edge.tableView v B.dest (v 22).toNat n) = [] ∧
      ∀ a, 256 < a → v a = s a) := by
  apply (run lay input fit wide scale).mono (Finset.Subset.refl _)
    (by rw [ticks_eq, List.length_nil, zero_mul, zero_add])
  intro v fr r
  have nil : ids X V [] = [] := rfl
  have dense := r.output.dense
  have count := r.output.count
  have view := r.output.view
  rw [nil, List.map_nil] at dense
  rw [nil] at count view
  exact ⟨r, dense.count, count, view, dense.view, fun a high => fr a (empty_high high)⟩

theorem zero_representatives (A : Spec.Basis m 0) (t : Fin m → ℚ)
    (xs : List (Spec.Coeff 0)) (ne : xs ≠ []) : CleanList.representatives A t xs = [0] := by
  rw [CleanList.representatives_eq, ← CleanList.gather_eq, CleanList.gather,
    ParityKeys.zero_pairs A t xs ne, List.map_cons, List.map_nil]
  exact congrArg (fun x => [x]) (Subsingleton.elim _ _)

/-- A positive count with no physical coefficient words. The unique
class has last ID u-1 and winning ID 0, even for a nonzero target. -/
theorem zero_stride {A : Spec.Basis m 0} {X : IntTable m 0} {xs : List (Spec.Coeff 0)}
    (ne : xs ≠ []) (lay : Layout W B xs.length m 0) (input : Input B X V xs s)
    (fit : Fits w X V xs) (wide : ScoreRAM.scoreWidth w m 0 ≤ W.width)
    (scale : Scaled A t e X V) :
    Runs W text s (ticks xs.length m 0) (writes B X V xs) (fun v =>
      Result s B A t X V xs v ∧ v 22 = 1 ∧ v 220 = 1 ∧
      ParityKeys.readPairs B.work v = [(xs.length-1,0)] ∧ WinnerRAM.readout B.work v = [0] ∧
      List.ofFn (Edge.tableView v B.dest (v 22).toNat 0) = [0] ∧
      (copyLog B X V xs).flatMap DistinctRows.stored = []) := by
  apply (run lay input fit wide scale).result
  intro v _ h
  have rep := zero_representatives A t xs ne
  have pairs := ParityKeys.zero_pairs A t xs ne
  refine ⟨h, ?_, ?_, h.pairs.trans pairs, ?_, h.view.trans rep, ?_⟩
  · rw [h.rows.count, rep]; rfl
  · rw [h.count, rep]; rfl
  · rw [h.readout, pairs]; rfl
  · rw [copyLog, DistinctRows.gatherLog_stored, scale.gather xs, rep]
    simp

/-- With no matrix rows all scores are zero, so each winner precedes
every other member of the same parity class. -/
theorem no_residuals {A : Spec.Basis 0 n} {t : Fin 0 → ℚ} {X : IntTable 0 n} {V : Fin 0 → ℤ}
    {xs : List (Spec.Coeff n)} (lay : Layout W B xs.length 0 n) (input : Input B X V xs s)
    (fit : Fits w X V xs) (wide : ScoreRAM.scoreWidth w 0 n ≤ W.width)
    (scale : Scaled A t e X V) :
    Runs W text s (ticks xs.length 0 n) (writes B X V xs) (fun v =>
      Result s B A t X V xs v ∧ (∀ i : Fin xs.length, v (B.work.scores+i.val) = 0) ∧
      ∀ l i, (l,i) ∈ ParityKeys.readPairs B.work v → ∃ x, xs[l]? = some x ∧
        ∀ j y, xs[j]? = some y → CVP.NearTable.parity y = CVP.NearTable.parity x → i ≤ j) := by
  apply (run lay input fit wide scale).result
  intro v _ h
  refine ⟨h, fun i => ?_, fun l i mem => ?_⟩
  · rw [h.output.values i]
    simp [ScoreRAM.scores, ScoreRAM.score]
  · obtain ⟨x, _, hx, _, _, hall⟩ := h.first_minimum mem
    exact ⟨x, hx, fun j y hy eq => (hall j y hy eq).2.2 (by simp [CVPBase.Distance.squared])⟩

#print axioms empty_high
#print axioms empty_run
#print axioms zero_representatives
#print axioms zero_stride
#print axioms no_residuals

end CVPRelease.Represent
