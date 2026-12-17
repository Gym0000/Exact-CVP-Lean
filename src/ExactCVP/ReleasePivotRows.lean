import ExactCVP.ReleasePivotBezout

/-!
# Writes during nonzero column updates

The two indirect stores use row `i` and columns zero and `j`. Both
addresses are derived from the live stride, base and loop registers.
-/

namespace CVPRelease.Pivot

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr addr_lt Header writes)
open C5Text

private theorem pair_writes {p q : ℕ} {m : Memory} (above : 257 < p)
    (left : m 61 = p) (right : m 62 = q) :
    WritesOnly (Impl.ReduceBasis.ColumnPair.writes p q) (block ColumnPair.ops)
      m (evalBlock ColumnPair.ops m) := by
  apply WritesOnly.block
  · simp [ColumnPair.ops, Named.Op.lower]
  · simp (disch := omega) [ColumnPair.ops, Impl.ReduceBasis.ColumnPair.writes, writesIn,
      Named.Op.lower, bank, Op.writeAddress, Op.eval, Finsupp.update_apply, ite_eq_right, left, right]

private theorem row_writes {p d i : ℕ} {m : Memory} (j : Fin d)
    (above : 257 < p) (hi : i < d) (h : Header m p d j.val) (count : m 60 = (i+1 : ℕ)) :
    ∃ u, WritesOnly (writes p d) Columns.body m u ∧ u 60 = i ∧ Header u p d j.val := by
  let t := evalBlock Columns.locate m
  let x := addr p d i 0
  let y := addr p d i j.val
  have xp : p ≤ x := by simp [x, addr]
  have yp : p ≤ y := by unfold y addr; omega
  have xt : x < p + d*d := addr_lt (⟨i,hi⟩ : Fin d) ⟨0,by omega⟩
  have yt : y < p + d*d := addr_lt (⟨i,hi⟩ : Fin d) j
  have locate : WritesOnly (writes p d) (block Columns.locate) m t := by
    apply WritesOnly.block
    · simp [Columns.locate, Named.Op.lower]
    · simp [Columns.locate, writesIn, writes, Named.Op.lower, bank, Op.writeAddress]
  obtain ⟨rd,rp,rj,ro⟩ := h
  have reg : t 60 = i ∧ t 61 = x ∧ t 62 = y ∧ Header t p d j.val := by
    refine ⟨?_,?_,?_,⟨?_,?_,?_,?_⟩⟩
    all_goals simp [t, x, y, addr, Columns.locate, evalBlock, Named.Op.lower, bank, Op.eval,
      Finsupp.update_apply, rd, rp, rj, ro, count]
  obtain ⟨c,left,right,head⟩ := reg
  have pair := pair_writes (lt_of_lt_of_le above xp) left right
  have sub : Impl.ReduceBasis.ColumnPair.writes x y ⊆ writes p d := by
    intro k hk
    simp [Impl.ReduceBasis.ColumnPair.writes, writes] at hk ⊢
    omega
  have keep (k : ℕ) (hk : k ≤ 60) := pair.frame k
    (by simp [Impl.ReduceBasis.ColumnPair.writes]; omega)
  refine ⟨_,locate.seq (pair.mono sub), (keep 60 le_rfl).trans c, ?_⟩
  exact ⟨(keep 50 (by decide)).trans head.stride, (keep 52 (by decide)).trans head.base,
    (keep 54 (by decide)).trans head.offset, (keep 56 (by decide)).trans head.one⟩

theorem columns_writes {p d : ℕ} {m : Memory} (j : Fin d) (above : 257 < p)
    (h : Header m p d j.val) (count : m 60 = d) : ∃ u, WritesOnly (writes p d) Columns.code m u := by
  let I (i : ℕ) (s : Memory) := i ≤ d ∧ s 60 = i ∧ Header s p d j.val
  have stable {i s} (e : I i s) : I i (s.update ctl 1) := by
    obtain ⟨le,c,⟨rd,rp,rj,ro⟩⟩ := e
    refine ⟨le,?_,⟨?_,?_,?_,?_⟩⟩
    all_goals simpa [Finsupp.update_apply, show ctl = 256 from rfl]
  have body {i s} (e : I (i+1) s) : ∃ u, WritesOnly (writes p d) Columns.body s u ∧ I i u := by
    obtain ⟨u,path,c,head⟩ := row_writes j above e.1 e.2.2 e.2.1
    exact ⟨u,path,(Nat.le_succ _).trans e.1,c,head⟩
  obtain ⟨u,path,_⟩ := WritesOnly.countdown (r := 60) I (by simp [writes])
    (fun e => e.2.1) stable body (n := d) (m := m) ⟨le_rfl,count,h⟩
  exact ⟨u,path⟩

theorem step_writes {p d : ℕ} {m : Memory} (j : Fin d) (above : 257 < p)
    (h : Header m p d j.val) :
    ∃ u, WritesOnly (Impl.ReduceBasis.CompletionStep.writes p d) CompletionStep.code m u := by
  obtain ⟨t,bez⟩ := bezout_writes m
  have header : Header t p d j.val :=
    ⟨(bez.frame 50 (by decide)).trans h.stride, (bez.frame 52 (by decide)).trans h.base,
      (bez.frame 54 (by decide)).trans h.offset, (bez.frame 56 (by decide)).trans h.one⟩
  let s := evalBlock CompletionStep.prepare t
  have prep : WritesOnly {20,43,44,60} (block CompletionStep.prepare) t s := by
    apply WritesOnly.block
    · simp [CompletionStep.prepare, Named.Op.lower]
    · simp [CompletionStep.prepare, writesIn, Named.Op.lower, bank, Op.writeAddress]
  have fresh : Header s p d j.val :=
    ⟨(prep.frame 50 (by decide)).trans header.stride, (prep.frame 52 (by decide)).trans header.base,
      (prep.frame 54 (by decide)).trans header.offset, (prep.frame 56 (by decide)).trans header.one⟩
  have count : s 60 = d := by
    simp [s, CompletionStep.prepare, evalBlock, Named.Op.lower, bank, Op.eval,
      Finsupp.update_apply, header.stride]
  obtain ⟨v,cols⟩ := columns_writes j above fresh count
  unfold Impl.ReduceBasis.CompletionStep.writes
  exact ⟨v,(bez.mono Finset.subset_union_left).seq
    ((prep.mono (Finset.subset_union_left.trans Finset.subset_union_right)).seq
      (cols.mono (Finset.subset_union_right.trans Finset.subset_union_right)))⟩

#print axioms columns_writes
#print axioms step_writes

end CVPRelease.Pivot
