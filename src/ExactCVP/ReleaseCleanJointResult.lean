import ExactCVP.ReleaseCleanJointPreserve

/-! # Returning contract and readout at the original metric -/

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

/-- The former result descriptor is reused by trim. Its high arrays,
including the ordered ID stream, remain available through their bases. -/
structure Result (s : Mem) (B : Bases) (c : Params) (dst : ℕ) (A : Basis m n)
    (t : Fin m → ℚ) (X : IntTable m n) (V : Fin m → ℤ) (xs : List (Coeff n))
    (v : Mem) : Prop where
  trimmed : Trimmed B c dst A t X V xs v
  scaled : TrimRAM.Represents c A t (margin c) (representatives A t xs)
    (values X V (representatives A t xs))
  before : ∃ y, First s B c dst A t X V xs y ∧ ∀ i ∈ earlier B xs.length m n, v i = y i
  kept : Preserved s B c dst A t X V xs v
  frame : SameOutside (writes B c dst A t X V xs) s v

theorem result (l : Layout W B c dst xs.length m n) (input : Input B c dst X V xs s)
    (hs : Edge.Fits W.width (ScoreRAM.scores X V xs.get)) (scale : Scaled A t c.e X V)
    (qpos : 0 < c.q) (first : First s B c dst A t X V xs y)
    (gather : SameOutside (gatherWrites c (ids X V xs).length) y z)
    (finish : SameOutside (finishWrites c dst (values X V (representatives A t xs)) n) z v)
    (out : Trimmed B c dst A t X V xs v) :
    Result s B c dst A t X V xs v := by
  have fr := (first.result.output.frame.union_trans gather).union_trans finish
  exact ⟨out, metric scale qpos _, ⟨y, first, keep_earlier l (ids_le xs)
    (winner_count scale xs) (gather.union_trans finish)⟩,
    preserved l input hs scale qpos fr, fr⟩

/-- All stages use the same memory, window and fixed text. -/
theorem run (l : Layout W B c dst xs.length m n) (input : Input B c dst X V xs s)
    (fit : Represent.Fits w X V xs) (wide : width c w m n ≤ W.width)
    (scale : Scaled A t c.e X V) (qpos : 0 < c.q) :
    Runs W text s (ticks c xs.length m n) (writes B c dst A t X V xs)
      (Result s B c dst A t X V xs) := by
  have start : Runs W scoredText s (scoredTicks xs.length m n (ids X V xs).length)
      (scoredWrites B c X V xs) (fun z => Scored B c dst X V (representatives A t xs) z ∧
        ∃ y, First s B c dst A t X V xs y ∧
          SameOutside (gatherWrites c (ids X V xs).length) y z) := by
    apply (represent_run l input fit wide scale).seq
    intro a _ first
    obtain ⟨b, link, ready⟩ := score_setup l first
    obtain ⟨_, gather, _, out⟩ := gather_exact l fit wide scale ready
    exact ((link.enlarge Finset.subset_union_left).seq (gather.enlarge Finset.subset_union_right)).runs
      ⟨out, a, first, link.frame.union_trans gather.frame⟩
  have path := start.seq (t₂ := finishText)
    (F := finishWrites c dst (values X V (representatives A t xs)) n)
    (next := Result s B c dst A t X V xs)
    (fun _ _ h => (finish_run l fit wide scale qpos h.1).result
      (fun _ fr out => result l input (fit.scores (score_width wide)) scale qpos
        h.2.choose_spec.1 h.2.choose_spec.2 fr out))
  exact path.mono (Finset.Subset.refl _)
    (tick_bound (ids_le xs) (winner_count scale xs) _) (fun _ _ h => h)

theorem Result.words (h : Result s B c dst A t X V xs v) :
    let ys := answer c A t xs
    WordsAt v dst (List.ofFn (fun i : Fin (ys.length*n) => ys.get i.divNat i.modNat)) :=
  Edge.rowAt_iff_words.mp (Edge.tableAt_iff_flat.mp h.trimmed.dense)

theorem Result.measured (h : Result s B c dst A t X V xs v) :
    v 220 = TrimRAM.minimum (values X V (representatives A t xs)) ∧
    v 22 = ((2^(c.a+18*c.d) : ℕ) : ℤ) ∧
    v 46 + v 22 = ((CleanList.trim A t (margin c) (representatives A t xs)).length : ℤ) ∧
    (0 < v 46 ↔ 2^(c.a+18*c.d) < (CleanList.trim A t (margin c) (representatives A t xs)).length) :=
  ⟨h.trimmed.physical.index.ready.low, h.trimmed.measured h.scaled⟩

theorem Result.cutoff (h : Result s B c dst A t X V xs v) :
    (0 < v 46 → v 41 = 0 ∧ TrimRAM.readIDs v = [] ∧ TrimRAM.readRows n v = [] ∧
      ∀ i < xs.length*n, v (dst+i) = s (dst+i)) ∧
    (v 46 ≤ 0 → v 41 = v 46 + v 22 ∧
      TrimRAM.readRows n v = CleanList.trim A t (margin c) (representatives A t xs)) := by
  obtain ⟨reject, accept⟩ := h.trimmed.cutoff h.scaled
  refine ⟨fun gt => ?_, accept⟩
  obtain ⟨zero, empty, rows⟩ := reject gt
  have eq : answer c A t xs = [] := h.trimmed.read.symm.trans rows
  exact ⟨zero, empty, rows, fun i hi => h.kept.outputTail i (by simp [eq]) hi⟩

/-- Link each compact score to an original occurrence and its original
unscaled signed coefficient words. All of these arrays are still resident. -/
theorem Result.winner (h : Result s B c dst A t X V xs v)
    (j : Fin (representatives A t xs).length) :
    ∃ i : Fin xs.length, v (B.work.out+j.val) = (i.val : ℤ) ∧
      xs.get i = (representatives A t xs).get j ∧
      v (c.scores+j.val) = v (B.work.scores+i.val) ∧
      (v (c.scores+j.val) : ℚ) =
        (c.e : ℚ)^2 * CVPBase.Distance.squared A t (xs.get i) ∧
      ∀ d : Fin n, v (B.dest+j.val*n+d.val) = s (B.source+i.val*n+d.val) := by
  obtain ⟨a, first, keep⟩ := h.before
  obtain ⟨i, id, row, _⟩ := first.result.read j
  have len := first.result.output.count.symm.trans first.result.count
  rw [Int.natCast_inj] at len
  have hj := j.isLt.trans_le (len.ge.trans (ids_le xs))
  have saved := h.trimmed.physical.index.ready.input.resident.data j
  have old : v (B.work.scores+i.val) = ScoreRAM.score X V (xs.get i) :=
    (keep _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_rg.mpr (by omega))))))).trans
        (first.result.output.values i)
  refine ⟨i, ?_, row, ?_, ?_, ?_⟩
  · exact (keep _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (WinnerRAM.mem_buffers.mpr (.inr (by omega))))))).trans id
  · rw [saved, old, row]
    rfl
  · rw [saved, row]
    exact h.scaled.values j
  · intro d
    rw [h.trimmed.physical.input.data j d, ← row, ← h.kept.original.rows i d]
    exact h.kept.original.original _ (Finset.mem_union_right _ (Edge.row_mem B.source i d))

#print axioms run
#print axioms Result.words
#print axioms Result.winner
#print axioms Result.cutoff

end CVPRelease.CleanJoint
