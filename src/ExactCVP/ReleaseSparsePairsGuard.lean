import ExactCVP.ReleaseSparsePairsEmpty

/-! # The physical positive-count guard around scoring, selection and retrieval -/

namespace CVPRelease.SparsePairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)

variable {W : Window} {s a b : LinftySVP.Algorithm.Memory} {D : Bases} {u v m n w : ℕ}
  {X : IntTable u n} {Y : IntTable v n} {h : Coeff n}

variable {c p q d : ℕ} {Z : IntTable c n} {M : IntTable m n} {t : Fin m → ℤ}

structure GuardLayout (W : Window) (D : Bases) (m n c : ℕ) : Prop where
  table : ScoreRAM.TableLayout W D.matrix D.target D.sums D.scores m n c
  answer : Region W D.answer n
  sumsFree : Disjoint (rg D.sums (c*n)) (rg D.answer n)
  scoresFree : Disjoint (rg D.scores c) (rg D.answer n)

theorem GuardLayout.sums (l : GuardLayout W D m n c) : Region W D.sums (c*n) :=
  ⟨l.table.zHigh, l.table.zEnd⟩

theorem GuardLayout.scores (l : GuardLayout W D m n c) : Region W D.scores c :=
  ⟨l.table.outHigh, l.table.outEnd⟩

def guardWrites (D : Bases) (c n : ℕ) :=
  ScoreRAM.selectWrites D.scores c ∪ copyWrites D.answer n

theorem empty_sub : emptyWrites D.answer n ⊆ guardWrites D c n := by
  intro j hj
  rw [emptyWrites, Finset.mem_union, emptyInitWrites, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_insert, Finset.mem_singleton] at hj
  rw [guardWrites, Finset.mem_union, ScoreRAM.mem_selectWrites, copyWrites, Finset.mem_insert]
  rcases hj with low | high
  · left
    omega
  · exact .inr (.inr high)

theorem copy_keep {f : Fin d → ℤ} (fr : SameOutside (copyWrites p n) s a)
    (high : 258 ≤ q) (dis : Disjoint (rg q d) (rg p n)) (data : RowAt s q f) :
    RowAt a q f := by
  intro j
  have free := Finset.disjoint_left.mp dis (show q+j.val ∈ rg q d from mem_rg.mpr (by omega))
  rw [mem_rg] at free
  exact (fr _ (by rw [mem_copyWrites]; omega)).trans (data j)

theorem Cursor.after_select (cur : Cursor D.answer n 0 s)
    (fr : SameOutside (ScoreRAM.selectWrites D.scores c) s a) (high : 258 ≤ D.scores) :
    Cursor D.answer n 0 a := by
  refine ⟨(fr 40 ?_).trans cur.one, (fr 41 ?_).trans cur.count,
    (fr 52 ?_).trans cur.index, (fr 53 ?_).trans cur.dest⟩ <;>
    rw [ScoreRAM.mem_selectWrites] <;> omega

/-- The selected row is copied to a fixed answer location. The source pointer,
first minimizing index, minimum and complete table of scores remain available. -/
structure Scanned (D : Bases) (M : IntTable m n) (t : Fin m → ℤ) (Z : IntTable c n)
    (s : LinftySVP.Algorithm.Memory) : Prop where
  sums : TableAt s D.sums Z
  scores : RowAt s D.scores (ScoreRAM.scores M t Z)
  sumEnd : s 28 = ((D.sums+c*n : ℕ) : ℤ)
  scoreEnd : s 31 = ((D.scores+c : ℕ) : ℤ)
  cursor : Cursor D.answer 0 n s
  control : s ctl = 1
  empty : c = 0 → RowAt s D.answer (0 : Coeff n) ∧ s 33 = 0 ∧ s 220 = 0
  winner : 0 < c → ∃ i, ScoreRAM.Best (ScoreRAM.scores M t Z) c i ∧
    s 33 = (i.val : ℤ) ∧ s 220 = ScoreRAM.scores M t Z i ∧
    s 50 = ((D.sums+i.val*n : ℕ) : ℤ) ∧ RowAt s D.answer (Z i)

theorem select_copy_exact (pos : 0 < c) (lay : GuardLayout W D m n c)
    (input : ScoreRAM.TableInput D.matrix D.target D.sums D.scores M t Z s)
    (cur : Cursor D.answer n 0 s) (hm : FitsTable w M) (ht : Fits w t) (hz : FitsTable w Z)
    (wide : ScoreRAM.scoreWidth w m n + 1 ≤ (W.env 0).width) :
    ∃ b, ExactRun W (.seq ScoreRAM.selectText copyText) s b
      (ScoreRAM.selectTicks c m n + copyTicks n) (guardWrites D c n) ∧ Scanned D M t Z b := by
  obtain ⟨a, select, result⟩ := ScoreRAM.select_exact pos lay.table input hm ht hz wide
  obtain ⟨i, best, idx, score⟩ := result.winner
  have fit : Fits (W.env 0).width (Z i) := by
    intro j
    apply (hz i j).trans
    unfold ScoreRAM.scoreWidth ScoreRAM.dotWidth at wide
    omega
  obtain ⟨b, copy, done, vals, ptr, last⟩ := copy_exact i lay.sums lay.answer lay.sumsFree
    lay.scores.size idx result.input.args.coeff result.input.args.cols result.input.zs fit
    (cur.after_select select.frame lay.scores.high)
  have full : ExactRun W (.seq ScoreRAM.selectText copyText) s b
      (ScoreRAM.selectTicks c m n + copyTicks n) (guardWrites D c n) :=
    (select.enlarge Finset.subset_union_left).seq (copy.toExactRun.enlarge Finset.subset_union_right)
  have high := lay.answer.high
  refine ⟨b, full, Edge.tableAt_iff_flat.mpr (copy_keep copy.frame lay.sums.high lay.sumsFree
    (Edge.tableAt_iff_flat.mp result.input.zs)), copy_keep copy.frame lay.scores.high
    lay.scoresFree result.values, (copy.frame 28 ?_).trans result.endpoints.ptr,
    (copy.frame 31 ?_).trans result.endpoints.dest, done, last, fun bad => (pos.ne' bad).elim,
    fun _ => ⟨i, best, (copy.frame 33 ?_).trans idx, (copy.frame 220 ?_).trans score, ptr, vals⟩⟩ <;>
    rw [mem_copyWrites] <;> omega

theorem guarded_empty (lay : GuardLayout W D m n 0) {Z : IntTable 0 n}
    (input : ScoreRAM.TableInput D.matrix D.target D.sums D.scores M t Z s)
    (cur : Cursor D.answer n 0 s) :
    ∃ b, ExactRun W guardedText s b (guardTicks 0 m n) (emptyWrites D.answer n) ∧
      Scanned D M t Z b := by
  have rq : Region W D.sums 0 := by simpa using lay.sums
  obtain ⟨a, path, done, vals, ptr, dest, idx, score, last⟩ :=
    empty_exact lay.answer rq lay.scores input.args.coeff input.args.dest cur
  have tr : Build.Trace W (emptyWrites D.answer n) emptyText s a (emptyTicks n) :=
    ⟨path.steps, path.frame, path.writes⟩
  have off : ¬ 0 < s 215 := by simp [input.args.count]
  have fit : LinftySVP.Algorithm.bits (s 215) ≤ (W.env 0).width := by
    rw [input.args.count]
    exact Nat.zero_le _
  have ctrl : ctl ∈ emptyWrites D.answer n :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (by decide : ctl ∈ loopLow))
  have no := Build.Trace.ifNonpos (r := ⟨215, by decide⟩)
    (a := .seq ScoreRAM.selectText copyText) off lay.answer.room fit ctrl tr
  have same : a.update ctl 1 = a := by rw [← last, Finsupp.update_self]
  rw [same] at no
  refine ⟨a, ⟨no.steps, no.frame, no.writes⟩, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
    ?_, dest, done, last, fun _ => ⟨vals, idx, score⟩, fun bad => (Nat.lt_irrefl _ bad).elim⟩
  simpa using ptr

/-- The count in 215 is tested by the RAM. In particular there is no
unconditional load of score zero when the product is empty. -/
theorem guard_exact (lay : GuardLayout W D m n c)
    (input : ScoreRAM.TableInput D.matrix D.target D.sums D.scores M t Z s)
    (cur : Cursor D.answer n 0 s) (hm : FitsTable w M) (ht : Fits w t) (hz : FitsTable w Z)
    (wide : ScoreRAM.scoreWidth w m n + 1 ≤ (W.env 0).width) :
    ∃ b, ExactRun W guardedText s b (guardTicks c m n) (guardWrites D c n) ∧
      Scanned D M t Z b := by
  by_cases pos : 0 < c
  · obtain ⟨a, path, result⟩ := select_copy_exact pos lay input cur hm ht hz wide
    have tr : Build.Trace W (guardWrites D c n) (.seq ScoreRAM.selectText copyText) s a
        (ScoreRAM.selectTicks c m n + copyTicks n) := ⟨path.steps, path.frame, path.writes⟩
    have on : 0 < s 215 := by rw [input.args.count]; exact_mod_cast pos
    have fit : LinftySVP.Algorithm.bits (s 215) ≤ (W.env 0).width := by
      rw [input.args.count]
      exact address_word lay.scores.size
    have yes := Build.Trace.ifPos (r := ⟨215, by decide⟩) (b := emptyText) on lay.answer.room fit tr
    rw [guardTicks, ite_eq_left pos]
    exact ⟨a, ⟨yes.steps, yes.frame, yes.writes⟩, result⟩
  · have eq : c = 0 := by omega
    subst c
    obtain ⟨a, path, result⟩ := guarded_empty lay input cur
    exact ⟨a, path.enlarge empty_sub, result⟩

#print axioms guarded_empty
#print axioms select_copy_exact
#print axioms guard_exact

end CVPRelease.SparsePairs
