import ExactCVP.ReleasePivotIdentity
import ExactCVP.ReleasePivotRows

/-!
# Exact physical write set for the fixed C5 completion text

The proof uses only the rank and matrix pointer to locate stores. It does
not constrain the data in the input vector, destination or scratch bank.
-/

namespace CVPRelease.Pivot

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (Header)
open LinftySVP.Layered.Main.Impl.ReduceBasis.Completion (writes)
open RSA.RAM.Lib

variable {p d : ℕ} {m : Memory}

private theorem start_writes (above : 257 < p) (pos : 0 < d)
    (rank : m 50 = d) (ptr : m 52 = p) :
    ∃ u, WritesOnly (writes p d) C5Text.Completion.start m u ∧
      Header u p d 1 ∧ u 55 = (d-1 : ℕ) := by
  obtain ⟨a,idPath⟩ := identity_writes above rank ptr
  have idSub : Impl.ReduceBasis.Identity.writes p d ⊆ writes p d := by
    intro i hi
    simp [Impl.ReduceBasis.Identity.writes,writes] at hi ⊢
    omega
  let b := evalBlock C5Text.Completion.readHead a
  have read : WritesOnly (writes p d) (block C5Text.Completion.readHead) a b := by
    apply WritesOnly.block
    · simp [C5Text.Completion.readHead, Named.Op.lower]
    · simp [C5Text.Completion.readHead, writesIn, writes, Named.Op.lower, bank, Op.writeAddress]
  obtain ⟨c,sgn⟩ := sign_writes 58 59 b
  have sgSub : ({ctl, (59 : Fin 256).val} : Finset ℕ) ⊆ writes p d := by
    intro i hi
    simp [writes] at hi ⊢
    omega
  have first := (idPath.mono idSub).seq (read.seq (sgn.mono sgSub))
  have keep (i : ℕ) (lo : 50 ≤ i) (hi : i ≤ 52) :=
    first.frame i (by simp [writes, show ctl = 256 from rfl]; omega)
  have rd := (keep 50 le_rfl (by decide)).trans rank
  have rp := (keep 52 (by decide) le_rfl).trans ptr
  let u := evalBlock C5Text.Completion.commitHead c
  have commit : WritesOnly (writes p d) (block C5Text.Completion.commitHead) c u := by
    apply WritesOnly.block
    · simp [C5Text.Completion.commitHead, Named.Op.lower]
    · have := Nat.le_mul_self d
      simp [C5Text.Completion.commitHead, writesIn, writes, Named.Op.lower, bank, Op.writeAddress, rp]
      omega
  refine ⟨u,(idPath.mono idSub).seq (read.seq ((sgn.mono sgSub).seq commit)),⟨?_,?_,?_,?_⟩,?_⟩
  all_goals
    simp (disch := omega) [u, C5Text.Completion.commitHead, evalBlock, Named.Op.lower,
      bank, Op.eval, Finsupp.update_apply, ite_eq_right, rd, rp, Nat.cast_sub pos]

private theorem body_writes (above : 257 < p) (j : Fin d) (k : ℕ)
    (h : Header m p d j.val) (left : m 55 = (k+1 : ℕ)) :
    ∃ u, WritesOnly (writes p d) C5Text.Completion.body m u ∧
      Header u p d (j.val+1) ∧ u 55 = k := by
  let t := evalBlock C5Text.Completion.probe m
  have probe : WritesOnly {21,58,59} (block C5Text.Completion.probe) m t := by
    apply WritesOnly.block
    · simp [C5Text.Completion.probe, Named.Op.lower]
    · simp [C5Text.Completion.probe, writesIn, Named.Op.lower, bank, Op.writeAddress]
  have head : Header t p d j.val :=
    ⟨(probe.frame 50 (by decide)).trans h.stride, (probe.frame 52 (by decide)).trans h.base,
      (probe.frame 54 (by decide)).trans h.offset, (probe.frame 56 (by decide)).trans h.one⟩
  have act : ∃ v, WritesOnly (Impl.ReduceBasis.CompletionStep.writes p d)
      C5Text.Completion.act t v := by
    by_cases on : 0 < t 58
    · obtain ⟨v,step⟩ := step_writes j above head
      exact ⟨v,WritesOnly.ifPos (r := 58) on step⟩
    · exact ⟨_,WritesOnly.ifNonpos (r := 58) on
        (by simp [Impl.ReduceBasis.CompletionStep.writes, Impl.ReduceBasis.Bezout.writes])
        (WritesOnly.skip _ _)⟩
  obtain ⟨v,select⟩ := act
  have saved (i : ℕ) (lo : 50 ≤ i) (hi : i ≤ 56) : v i = m i := by
    apply (select.frame i _).trans (probe.frame i (by simp; omega))
    simp [Impl.ReduceBasis.CompletionStep.writes, Impl.ReduceBasis.Bezout.writes,
      Impl.ReduceBasis.Columns.writes, show ctl = 256 from rfl]
    omega
  have rd := (saved 50 le_rfl (by decide)).trans h.stride
  have rp := (saved 52 (by decide) (by decide)).trans h.base
  have rj := (saved 54 (by decide) (by decide)).trans h.offset
  have rk := (saved 55 (by decide) (by decide)).trans left
  have ro := (saved 56 (by decide) le_rfl).trans h.one
  let u := evalBlock C5Text.Completion.advance v
  have advance : WritesOnly (writes p d) (block C5Text.Completion.advance) v u := by
    apply WritesOnly.block
    · simp [C5Text.Completion.advance, Named.Op.lower]
    · simp [C5Text.Completion.advance, writesIn, writes, Named.Op.lower, bank, Op.writeAddress]
  have sub : Impl.ReduceBasis.CompletionStep.writes p d ⊆ writes p d := by
    intro i hi
    simp [Impl.ReduceBasis.CompletionStep.writes, Impl.ReduceBasis.Bezout.writes,
      Impl.ReduceBasis.Columns.writes, writes] at hi ⊢
    omega
  have pr := probe.mono (F := writes p d) (by intro i hi; simp [writes] at hi ⊢; omega)
  refine ⟨u,pr.seq ((select.mono sub).seq advance),⟨?_,?_,?_,?_⟩,?_⟩
  all_goals simp [u, C5Text.Completion.advance, evalBlock, Named.Op.lower, bank, Op.eval,
    Finsupp.update_apply, rd, rp, rj, rk, ro]

private theorem loop_writes (above : 257 < p) (pos : 0 < d)
    (h : Header m p d 1) (count : m 55 = (d-1 : ℕ)) :
    ∃ u, WritesOnly (writes p d) C5Text.Completion.loopCode m u := by
  let I (k : ℕ) (s : Memory) := s 55 = k ∧ ∃ j, j + k = d ∧ Header s p d j
  have stable {k s} (e : I k s) : I k (s.update ctl 1) := by
    obtain ⟨c,j,eq,⟨rd,rp,rj,ro⟩⟩ := e
    refine ⟨?_,j,eq,⟨?_,?_,?_,?_⟩⟩
    all_goals simpa [Finsupp.update_apply, show ctl = 256 from rfl]
  have iter {k s} (e : I (k+1) s) :
      ∃ u, WritesOnly (writes p d) C5Text.Completion.body s u ∧ I k u := by
    obtain ⟨c,j,eq,head⟩ := e
    obtain ⟨u,one,next,rem⟩ := body_writes above ⟨j,by omega⟩ k head c
    exact ⟨u,one,rem,j+1,by omega,next⟩
  obtain ⟨u,path,_⟩ := WritesOnly.countdown (r := 55) I (by simp [writes])
    (fun e => e.1) stable iter (n := d-1) (m := m) ⟨count,1,by omega,h⟩
  exact ⟨u,path⟩

/-- Arbitrary placement and every intermediate write, including control transfers.
This applies also to the rank-zero branch. -/
theorem completion_prefix {w : Window} {u : Memory} {k : ℕ} (above : 257 < p)
    (rank : m 50 = d) (ptr : m 52 = p) (path : Steps w C5Text.code m u k) :
    PrefixIn C5Text.code m k (writes p d) := by
  by_cases hd : 0 < d
  · obtain ⟨a,start,h,c⟩ := start_writes above hd rank ptr
    obtain ⟨b,loop⟩ := loop_writes above hd h c
    have on : 0 < m 50 := by omega
    exact (WritesOnly.ifPos (r := 50) (b := .skip) on (start.seq loop)).prefixIn path
  · have off : ¬0 < m 50 := by omega
    exact (WritesOnly.ifNonpos (r := 50) (a := .seq C5Text.Completion.start
      C5Text.Completion.loopCode) off (by simp [writes]) (WritesOnly.skip _ _)).prefixIn path

#print axioms completion_prefix

end CVPRelease.Pivot
