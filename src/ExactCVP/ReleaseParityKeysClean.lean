import ExactCVP.ReleaseParityKeysRun

/-!
# Reading CleanList pairs and representatives out of actual memory

The output array contains winning IDs only. The last IDs can be read
back via the preserved keys and the one-based final stamps. These views
are specifications of memory, with no extra code or score pass.
-/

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

variable {W : Window} {B : Bases} {m n p : ℕ} {s v : Mem}
  {xs : List (Spec.Coeff n)} {score : Fin xs.length → ℤ}
  {A : Spec.Basis m n} {t : Fin m → ℚ}

def pairAt (B : Bases) (v : Mem) (id : ℤ) : ℕ × ℕ :=
  ((v (B.last+(v (B.keys+id.toNat)).toNat)).toNat - 1, id.toNat)

def readPairs (B : Bases) (v : Mem) : List (ℕ × ℕ) :=
  (WinnerRAM.readout B v).map (pairAt B v)

def readRows (p n : ℕ) (B : Bases) (v : Mem) : List (Spec.Coeff n) :=
  (WinnerRAM.readout B v).map fun id => Edge.rowView v (p+id.toNat*n) n

theorem Result.pair_at (r : Result s p B xs score v) {q : Fin xs.length × Fin xs.length}
    (hq : q ∈ Winners.pairs (keys xs) score) :
    pairAt B v q.2.val = (q.1.val, q.2.val) := by
  obtain ⟨i, hi⟩ := (WinnerOrder.mem_pairs_iff_pick _ _).mp hq
  obtain ⟨d, hd, eq, rfl⟩ := (WinnerOrder.pick_eq_some _).mp hi
  have last := (r.ready.dict i).last
  rw [hd, WinnerRAM.stamp, ← eq] at last
  have same := WinnerOrder.key_snd _ _ hq
  change keys xs d.winner = keys xs i at same
  change pairAt B v d.winner.val = (i.val, d.winner.val)
  simp only [pairAt, Int.toNat_natCast, r.ready.input.keys, same, last, Prod.mk.injEq, and_true]
  omega

theorem Result.pairs (r : Result s p B xs score v) :
    readPairs B v = (Winners.pairs (keys xs) score).map fun q => (q.1.val, q.2.val) := by
  rw [readPairs, r.view, Winners.ids, List.map_map, List.map_map]
  exact List.map_congr_left fun _ hq => r.pair_at hq

theorem Result.rows (r : Result s p B xs score v) :
    readRows p n B v = (Winners.ids (keys xs) score).map xs.get := by
  rw [readRows, r.view, List.map_map]
  apply List.map_congr_left
  intro i _
  funext j
  simp only [Function.comp_apply, Int.toNat_natCast]
  exact r.input.coeff i j

/-- The same physical output is specified as an integer stream, an ordered
list of pairs, and a gather from the unchanged signed coefficient table. -/
structure Selected (s : Mem) (p : ℕ) (B : Bases) (A : Spec.Basis m n) (t : Fin m → ℚ)
    (xs : List (Spec.Coeff n)) (v : Mem) : Prop where
  result : Result s p B xs (WinnerClient.score A t xs) v
  count : v 220 = ((CleanList.selectIds A t xs).length : ℤ)
  words : WordsAt v B.out ((CleanList.selectIds A t xs).map (fun q => (q.2 : ℤ)))
  view : WinnerRAM.readout B v = (CleanList.selectIds A t xs).map (fun q => (q.2 : ℤ))
  pairs : readPairs B v = CleanList.selectIds A t xs
  rows : readRows p n B v = CVP.NearTable.representatives A t xs

theorem Result.selected (r : Result s p B xs (WinnerClient.score A t xs) v) :
    Selected s p B A t xs v := by
  refine ⟨r, ?_, ?_, r.view.trans (ids_eq ..), r.pairs.trans (pairs_eq ..),
    r.rows.trans (gather_eq ..)⟩
  · rw [r.count, ← pairs_eq, Winners.ids, List.length_map, List.length_map]
  · rw [← ids_eq]
    exact r.words

theorem Selected.ordered (h : Selected s p B A t xs v) :
    (readPairs B v).Pairwise (fun a b => a.1 < b.1) :=
  h.pairs.symm ▸ CleanList.selectIds_ordered A t xs

/-- Every decoded pair names actual source occurrences. The winner is the
earliest of all minimum-distance rows, even for identical coefficient rows. -/
theorem Selected.first_minimum (h : Selected s p B A t xs v) {l w : ℕ}
    (mem : (l, w) ∈ readPairs B v) :
    ∃ x y, xs[l]? = some x ∧ xs[w]? = some y ∧
      CVP.NearTable.parity x = CVP.NearTable.parity y ∧
      ∀ (j : ℕ) (z : Spec.Coeff n), xs[j]? = some z →
        CVP.NearTable.parity z = CVP.NearTable.parity x →
        j ≤ l ∧ CVPBase.Distance.squared A t y ≤ CVPBase.Distance.squared A t z ∧
        (CVPBase.Distance.squared A t y = CVPBase.Distance.squared A t z → w ≤ j) := by
  rw [h.pairs] at mem
  exact CleanList.selectIds_spec A t mem

theorem clean_run (lay : Layout W p B xs.length n) (h : Input p B xs (WinnerClient.score A t xs) s)
    (hx : FitsTable W.width xs.get) (hs : Fits W.width (WinnerClient.score A t xs)) :
    Runs W text s (ticks xs.length n) (writes B xs (WinnerClient.score A t xs))
      (Selected s p B A t xs) :=
  (run lay h hx hs).result fun _ _ r => r.selected

/-- Accept the score stream format produced by ScoreRAM.list_run after
the caller has installed the parity descriptor. -/
theorem input_of_words (args : WinnerRAM.Args s B xs.length) (dim : s 202 = (n : ℤ))
    (base : s 217 = (p : ℤ)) (coeff : TableAt s p xs.get)
    (words : WordsAt s B.scores (xs.map (CVPBase.Distance.key A t))) :
    Input p B xs (WinnerClient.score A t xs) s := by
  refine ⟨args, dim, base, coeff, fun i => ?_⟩
  simpa [WinnerClient.score] using wordsAt_get words i.val (by simp)

/-- The imported score-width proof suffices if only the coefficient width
and the original CVP input are given. This theorem executes no scoring code. -/
theorem from_score_words {w : ℕ} (lay : Layout W p B xs.length n)
    (args : WinnerRAM.Args s B xs.length) (dim : s 202 = (n : ℤ)) (base : s 217 = (p : ℤ))
    (coeff : TableAt s p xs.get) (words : WordsAt s B.scores (xs.map (CVPBase.Distance.key A t)))
    (hx : ∀ x ∈ xs, Fits w x)
    (wide : ScoreRAM.scoreWidth (ScoreRAM.wireWidth A t w) m n ≤ W.width) :
    Runs W text s (ticks xs.length n) (writes B xs (WinnerClient.score A t xs))
      (Selected s p B A t xs) := by
  obtain ⟨mx, tv⟩ := ScoreRAM.cleared_bits A t w
  have fit := ScoreRAM.list_fit A t hx
  apply clean_run lay (input_of_words args dim base coeff words)
  · have le : ScoreRAM.wireWidth A t w ≤ W.width := by
      unfold ScoreRAM.scoreWidth ScoreRAM.dotWidth at wide
      omega
    exact fun i j => (fit i j).trans le
  · exact fun i => (ScoreRAM.score_bits mx tv (fit i)).trans wide

#print axioms Result.pair_at
#print axioms Result.rows
#print axioms input_of_words
#print axioms Result.pairs
#print axioms Result.selected
#print axioms Selected.ordered
#print axioms Selected.first_minimum
#print axioms clean_run
#print axioms from_score_words

end CVPRelease.ParityKeys
