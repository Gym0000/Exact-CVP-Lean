import ExactCVP.ReleaseCleanJointPlaced

/-! # Recovering original occurrences from the final memory -/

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

variable {W : Window} {B : Bases} {c : Params} {m n u k w dst : ℕ}
  {X : IntTable m n} {V : Fin m → ℤ} {xs : List (Coeff n)}
  {A : Basis m n} {t : Fin m → ℚ} {s y v z : Mem}

open CVPBase.Distance (squared)

/-- The compact scores can be read as a contiguous vector in winner order. -/
theorem Result.score_words (h : Result s B c dst A t X V xs v) :
    WordsAt v c.scores ((representatives A t xs).map (ScoreRAM.score X V)) := by
  have eq : List.ofFn (values X V (representatives A t xs)) =
      (representatives A t xs).map (ScoreRAM.score X V) := by
    unfold values ScoreRAM.scores
    rw [← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
  rw [← eq]
  exact Edge.rowAt_iff_words.mp h.trimmed.physical.index.ready.input.resident.data

theorem Result.id_words (h : Result s B c dst A t X V xs v) :
    WordsAt v B.work.out ((CleanList.selectIds A t xs).map (fun p => (p.2 : ℤ))) := by
  obtain ⟨a, first, keep⟩ := h.before
  intro i
  have len := congrArg List.length (first.result.readout.symm.trans first.result.output.view)
  have := i.isLt.trans_le (len.le.trans ((List.length_map _).le.trans (ids_le xs)))
  exact (keep _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_union_right _ (WinnerRAM.mem_buffers.mpr (.inr (by omega))))))).trans
      (first.result.words i)

/-- A winner ID read after the cutoff still denotes the first minimum
in its original class. The pair's first component is the class's last ID. -/
theorem Result.first_minimum (h : Result s B c dst A t X V xs v)
    (rank : Fin (representatives A t xs).length) :
    let i := (v (B.work.out+rank.val)).toNat
    ∃ last x y, (last,i) ∈ CleanList.selectIds A t xs ∧ xs[last]? = some x ∧
      xs[i]? = some y ∧ CVP.NearTable.parity x = CVP.NearTable.parity y ∧
      ∀ j z, xs[j]? = some z → CVP.NearTable.parity z = CVP.NearTable.parity x →
        j ≤ last ∧ squared A t y ≤ squared A t z ∧ (squared A t y = squared A t z → i ≤ j) := by
  obtain ⟨a, first, _⟩ := h.before
  have r := first.result
  have len := congrArg List.length (r.readout.symm.trans r.output.view)
  rw [List.length_map, List.length_map] at len
  have counts := r.output.count.symm.trans r.count
  rw [Int.natCast_inj] at counts
  have lt : rank.val < (CleanList.selectIds A t xs).length := by omega
  let p := (CleanList.selectIds A t xs)[rank.val]
  have id : (v (B.work.out+rank.val)).toNat = p.2 := by
    have hword := h.id_words ⟨rank.val, by rw [List.length_map]; exact lt⟩
    simp only [List.get_eq_getElem, List.getElem_map] at hword
    exact (congrArg Int.toNat hword).trans (Int.toNat_natCast p.2)
  dsimp only
  rw [id]
  have mem : (p.1, p.2) ∈ CleanList.selectIds A t xs := List.getElem_mem lt
  obtain ⟨x, y, hx, hy, same, best⟩ := CleanList.selectIds_spec A t mem
  exact ⟨p.1, x, y, mem, hx, hy, same, best⟩

/-- Starting with a checked output rank, follow the two stored IDs back
to the input row. This includes repeated occurrences and zero stride. -/
theorem Result.origin (h : Result s B c dst A t X V xs v)
    (j : Fin (answer c A t xs).length) :
    ∃ (r : Fin (representatives A t xs).length) (i : Fin xs.length),
      v (c.ids+j.val) = (r.val : ℤ) ∧ v (B.work.out+r.val) = (i.val : ℤ) ∧
      (answer c A t xs).get j = xs.get i ∧
      v (c.scores+r.val) = v (B.work.scores+i.val) ∧
      (∀ d : Fin n, v (dst+j.val*n+d.val) = s (B.source+i.val*n+d.val)) := by
  let f := values X V (representatives A t xs)
  have eq : (TrimRAM.selected c f).map (representatives A t xs).get = answer c A t xs :=
    h.scaled.checked_eq
  have lt : j.val < (TrimRAM.selected c f).length := by
    have len := congrArg List.length eq
    rw [List.length_map] at len
    exact j.isLt.trans_le len.ge
  let r := (TrimRAM.selected c f)[j.val]
  have row : (answer c A t xs).get j = (representatives A t xs).get r := by
    have hj : j.val < ((TrimRAM.selected c f).map (representatives A t xs).get).length :=
      by rw [List.length_map]; exact lt
    have e := List.getElem_of_eq eq hj
    rw [List.getElem_map] at e
    exact e.symm
  obtain ⟨i, word, original, score, _, src⟩ := h.winner r
  refine ⟨r, i, h.trimmed.physical.index.ids _ lt, word, row.trans original.symm, score, ?_⟩
  intro d
  have dense : Edge.TableAt v dst (answer c A t xs).get := h.trimmed.dense
  rw [dense j d, row, ← h.trimmed.physical.input.data r d]
  exact src d

#print axioms Result.score_words
#print axioms Result.id_words
#print axioms Result.first_minimum
#print axioms Result.origin

end CVPRelease.CleanJoint
