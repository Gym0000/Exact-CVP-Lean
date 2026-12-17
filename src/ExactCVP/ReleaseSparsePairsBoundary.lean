import ExactCVP.ReleaseSparsePairsSpace

/-! # Either missing list, zero rank and zero ambient dimension -/

namespace CVPRelease.SparsePairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)

variable {W : Window} {s a b : LinftySVP.Algorithm.Memory} {D : Bases} {u v m n w : ℕ}
  {X : IntTable u n} {Y : IntTable v n} {h : Coeff n}

variable {c k : ℕ} {M : IntTable m n} {t : Fin m → ℤ}

theorem no_pair_ticks (m n : ℕ) : searchTicks 0 m n = 8*n+22 := by
  simp [searchTicks, pairTicks, guardTicks, emptyTicks, writerTicks]
  omega

def bypassWrites (D : Bases) (n : ℕ) := pairWrites D 0 n ∪ emptyWrites D.answer n

/-- If either input is empty the program uses only the descriptor.
Even the other list, shift, cleared matrix and target can be arbitrary and
unbounded. No clock or space term is proportional to the surviving length. -/
theorem bypass (lay : Layout W D m n u v) (args : Args D m n u v s)
    (hu : LinftySVP.Algorithm.addressBits u ≤ (W.env 0).width)
    (hv : LinftySVP.Algorithm.addressBits v ≤ (W.env 0).width) (empty : u = 0 ∨ v = 0) :
    ∃ b, ExactRun W searchText s b (8*n+22) (bypassWrites D n) ∧
      RowAt b D.answer (0 : Coeff n) ∧ b 215 = 0 ∧ b 33 = 0 ∧ b 220 = 0 ∧
      b 28 = (D.sums : ℤ) ∧ b 31 = (D.scores : ℤ) ∧ b 53 = ((D.answer+n : ℕ) : ℤ) ∧
      (∀ j, 256 < j → j ∉ rg D.answer n → b j = s j) ∧ b 34 = s 34 := by
  have zero : u*v = 0 := Nat.mul_eq_zero.mpr empty
  obtain ⟨a, init, cur, count⟩ := start_exact (lay.pair hu hv) args.toPairArgs
  have stop : a 41 = 0 := by rw [cur.count, zero]; simp
  have off : ¬ 0 < a 41 := by omega
  have fit : LinftySVP.Algorithm.bits (a 41) ≤ (W.env 0).width := by
    rw [stop]; exact Nat.zero_le _
  have ctrl : ctl ∈ pairWrites D (u*v) n :=
    pair_sub (Finset.mem_union_left _ (by decide : ctl ∈ loopLow))
  have skip : ExactRun W (writer sumWord) a (a.update ctl 1) 3 (pairWrites D (u*v) n) :=
    ⟨Steps.whileDone off lay.answer.room fit,
      (SameOutside.refl _ _).update ctrl 1, prefixIn_whileDone off ctrl⟩
  have prep := init.toExactRun.seq skip
  have after := args.keep lay (prep.frame.mono Finset.subset_union_left)
  obtain ⟨b, setup, ready⟩ := answer_init lay.answer after.answer after.stride
  have setupSub : answerInitWrites ⊆ searchWrites D (u*v) n :=
    init_sub.trans Finset.subset_union_left
  have here := after.keep lay (setup.frame.mono setupSub)
  have bCount : b 215 = (↑(0 : ℕ) : ℤ) := by
    rw [setup.frame 215 (by decide)]
    have keep : 215 ≠ ctl := by decide
    simp [Finsupp.update_apply, keep, count, zero]
  have guard : GuardLayout W D m n 0 := zero ▸ lay.guard
  have input : ScoreRAM.TableInput D.matrix D.target D.sums D.scores
      (Edge.tableView b D.matrix m n) (Edge.rowView b D.target m) (Edge.tableView b D.sums 0 n) b :=
    ⟨⟨⟨here.dim, here.stride, here.matrix, here.target, here.dest⟩, bCount, here.scores⟩,
      fun _ _ => rfl, fun _ => rfl, fun i => Fin.elim0 i⟩
  obtain ⟨z, path, res⟩ := guarded_empty guard input ready
  have high := lay.answer.high
  have idx : z 215 = 0 := by
    apply Eq.trans _ bCount
    apply path.frame
    simp only [emptyWrites, Finset.mem_union, emptyInitWrites, Finset.mem_insert,
      Finset.mem_singleton, mem_loopWrites]
    omega
  rw [zero] at prep
  have full : ExactRun W searchText s z (8*n+22) (bypassWrites D n) := by
    rw [← no_pair_ticks m n, searchTicks, pairTicks, zero_mul]
    exact (prep.enlarge Finset.subset_union_left).seq
      ((setup.enlarge (init_sub.trans Finset.subset_union_left)).seq
        (path.enlarge Finset.subset_union_right))
  obtain ⟨vals, id, value⟩ := res.empty rfl
  refine ⟨z, full, vals, idx, id, value, by simpa using res.sumEnd,
    res.scoreEnd, res.cursor.dest, ?_, full.frame 34 ?_⟩
  · intro j hj sep
    apply full.frame
    simp only [bypassWrites, Finset.mem_union, mem_pairWrites, emptyWrites,
      emptyInitWrites, Finset.mem_insert, Finset.mem_singleton, mem_loopWrites, zero_mul]
    rw [mem_rg] at sep
    omega
  · simp only [bypassWrites, Finset.mem_union, mem_pairWrites, emptyWrites,
      emptyInitWrites, Finset.mem_insert, Finset.mem_singleton, mem_loopWrites, zero_mul]
    omega

theorem constant_first {f : Fin c → ℤ} (pos : 0 < c) {i : Fin c}
    (best : ScoreRAM.Best f c i) (same : ∀ j, f i = f j) : i.val = 0 :=
  Nat.eq_zero_of_le_zero (best.first ⟨0,pos⟩ pos (same _))

/-- There are still u*v scores at stride zero, all equal to the target norm.
The first ID wins even when there are no coefficient words. -/
theorem zero_rank {M : IntTable m 0} {X : IntTable u 0} {Y : IntTable v 0} {h : Coeff 0}
    (pos : 0 < u*v) (lay : Layout W D m 0 u v) (input : Input D M t X Y h s)
    (fit : Bounds w k M t X Y h) (wide : ScoreRAM.scoreWidth k m 0 + 1 ≤ (W.env 0).width) :
    Runs W searchText s (searchTicks (u*v) m 0) (searchWrites D (u*v) 0) (fun a =>
      a 33 = 0 ∧ a 220 = ∑ j, t j ^ 2 ∧ a 28 = (D.sums : ℤ) ∧ a 53 = (D.answer : ℤ) ∧
      ∀ i : Fin (u*v), a (D.scores+i.val) = ∑ j, t j ^ 2) := by
  obtain ⟨a, path, r⟩ := search_exact lay input fit wide
  obtain ⟨i, best, idx, minimum, _⟩ := r.scan.winner pos
  have eq (j : Fin (u*v)) : ScoreRAM.scores M t (rows X Y h) j = ∑ l, t l ^ 2 := by
    simp [ScoreRAM.scores, ScoreRAM.score, ScoreRAM.square, ScoreRAM.dot]
  have first := constant_first pos best (fun j => (eq i).trans (eq j).symm)
  exact path.runs ⟨by simpa [first] using idx, minimum.trans (eq i),
    by simpa using r.scan.sumEnd, r.scan.cursor.dest, fun j => (r.scan.scores j).trans (eq j)⟩

/-- A matrix with no rows gives zero for every score. The first row is
nevertheless retrieved and physically copied for positive rank. -/
theorem zero_ambient {M : IntTable 0 n} {t : Fin 0 → ℤ}
    (pos : 0 < u*v) (lay : Layout W D 0 n u v) (input : Input D M t X Y h s)
    (fit : Bounds w k M t X Y h) (wide : ScoreRAM.scoreWidth k 0 n + 1 ≤ (W.env 0).width) :
    Runs W searchText s (searchTicks (u*v) 0 n) (searchWrites D (u*v) n) (fun a =>
      a 33 = 0 ∧ a 220 = 0 ∧ RowAt a D.answer (rows X Y h ⟨0,pos⟩) ∧
      ∀ i : Fin (u*v), a (D.scores+i.val) = 0) := by
  obtain ⟨a, path, r⟩ := search_exact lay input fit wide
  obtain ⟨i, best, idx, minimum, _, copy⟩ := r.scan.winner pos
  have eq (j : Fin (u*v)) : ScoreRAM.scores M t (rows X Y h) j = 0 := by
    simp [ScoreRAM.scores, ScoreRAM.score]
  have first := constant_first pos best (fun j => (eq i).trans (eq j).symm)
  have id : i = ⟨0,pos⟩ := Fin.ext first
  exact path.runs ⟨by simpa [first] using idx, minimum.trans (eq i), id ▸ copy,
    fun j => (r.scan.scores j).trans (eq j)⟩

#print axioms bypass
#print axioms zero_rank
#print axioms zero_ambient

end CVPRelease.SparsePairs
