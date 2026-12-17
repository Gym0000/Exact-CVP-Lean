import ExactCVP.ReleaseCleanJointFirst

/-! # One indirect score read and one score store per winning occurrence -/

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

/-- Exact physical inputs to the second adapter. -/
structure Scored (B : Bases) (c : Params) (dst : ℕ) (X : IntTable m n) (V : Fin m → ℤ)
    (ys : List (Coeff n)) (s : Mem) : Prop where
  saved : Saved c dst s
  stride : s 211 = (n : ℤ)
  source : s 214 = (B.dest : ℤ)
  rows : Edge.TableAt s B.dest ys.get
  count : s 22 = (ys.length : ℤ)
  pointer : s 217 = (c.scores : ℤ)
  scores : Edge.RowAt s c.scores (values X V ys)

theorem compact {ys : List (Coeff n)}
    (out : DistinctRows.Materialized s c.scores
      (ys.map (fun r => fun _ : Fin 1 => ScoreRAM.score X V r))) :
    Edge.RowAt s c.scores (values X V ys) := by
  intro i
  have hi : i.val < (ys.map (fun r => fun _ : Fin 1 => ScoreRAM.score X V r)).length :=
    by simp
  have h := out.table ⟨i.val, hi⟩ 0
  simpa [List.get_eq_getElem, values, ScoreRAM.scores] using h

theorem scored_of_gather (l : Layout W B c dst xs.length m n)
    (scale : Scaled A t c.e X V) (h : Ready B c dst A t X V xs s)
    (fr : SameOutside (DistinctRows.gatherWrites c.scores (ids X V xs).length 1) s v)
    (data : DistinctRows.GatherInput B.work.scores B.work.out c.scores
      (column X V xs) (ids X V xs) v)
    (out : DistinctRows.Materialized v c.scores ((ids X V xs).map (column X V xs))) :
    Scored B c dst X V (representatives A t xs) v := by
  have := l.split.scoreHigh
  have keep (i : ℕ) (lo : 200 ≤ i) (hi : i < 256) :=
    fr i (by rw [DistinctRows.mem_gatherWrites]; omega)
  rw [column_map scale xs] at out
  refine ⟨h.saved.keep (fun i lo hi => keep i (by omega) (by omega)),
    (keep _ (by decide) (by decide)).trans h.stride,
    (keep _ (by decide) (by decide)).trans h.source, ?_, ?_, data.args.dest, compact out⟩
  · intro i j
    have sub := subrange (p := B.dest) (Nat.mul_le_mul_right n (winner_count scale xs))
    have mem : B.dest+i.val*n+j.val ∈ earlier B xs.length m n :=
      Finset.mem_union_right _ (sub (Edge.row_mem B.dest i j))
    have outside := Finset.disjoint_left.mp l.free mem
    have free : B.dest+i.val*n+j.val ∉ rg c.scores xs.length :=
      fun a => outside (Finset.mem_union_left _ (Finset.mem_union_left _ a))
    rw [mem_rg] at free
    have := l.split.srcHigh
    have := ids_le (X := X) (V := V) xs
    exact (fr _ (by rw [DistinctRows.mem_gatherWrites, Nat.mul_one]; omega)).trans (h.rows i j)
  · rw [← scale.count xs]
    exact data.args.count

noncomputable def scoreLog (B : Bases) (c : Params) (X : IntTable m n) (V : Fin m → ℤ)
    (xs : List (Coeff n)) :=
  DistinctRows.gatherLog B.work.scores B.work.out c.scores (column X V xs) (ids X V xs)

theorem score_stores (scale : Scaled A t c.e X V) (B : Bases) (xs : List (Coeff n)) :
    (scoreLog B c X V xs).flatMap DistinctRows.stored =
      (representatives A t xs).map (ScoreRAM.score X V) := by
  rw [scoreLog, DistinctRows.gatherLog_stored, column_map scale xs]
  simp [List.flatMap_map, List.ofFn_succ]
  induction representatives A t xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem gather_exact (l : Layout W B c dst xs.length m n) (fit : Represent.Fits w X V xs)
    (wide : width c w m n ≤ W.width) (scale : Scaled A t c.e X V)
    (h : Ready B c dst A t X V xs s) :
    ∃ y, ExactRun W DistinctRows.gather s y (DistinctRows.gatherTicks (ids X V xs).length 1)
        (DistinctRows.gatherWrites c.scores (ids X V xs).length 1) ∧
      Edge.Observed DistinctRows.gather s (scoreLog B c X V xs) ∧
      Scored B c dst X V (representatives A t xs) y := by
  have lay := l.gather (ids_le (X := X) (V := V) xs)
  have size := l.original.parity.win.out.count
  have words := column_fits fit wide
  obtain ⟨y, path, data, out⟩ := DistinctRows.gather_exact lay h.input size words
  exact ⟨y, path, DistinctRows.gather_accesses lay h.input size words,
    scored_of_gather l scale h path.frame data out⟩

theorem scored_run (l : Layout W B c dst xs.length m n) (input : Input B c dst X V xs s)
    (fit : Represent.Fits w X V xs) (wide : width c w m n ≤ W.width)
    (scale : Scaled A t c.e X V) :
    Runs W scoredText s (scoredTicks xs.length m n (ids X V xs).length)
      (scoredWrites B c X V xs) (Scored B c dst X V (representatives A t xs)) := by
  apply (represent_run l input fit wide scale).seq
  intro a _ first
  obtain ⟨b, link, ready⟩ := score_setup l first
  obtain ⟨_, gather, _, out⟩ := gather_exact l fit wide scale ready
  exact ((link.enlarge Finset.subset_union_left).seq
    (gather.enlarge Finset.subset_union_right)).runs out

#print axioms score_stores
#print axioms gather_exact
#print axioms scored_run

end CVPRelease.CleanJoint
