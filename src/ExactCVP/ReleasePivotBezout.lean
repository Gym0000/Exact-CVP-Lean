import ExactCVP.ReleasePivotTrace

/-!
# Actual write prefix of the signed Bézout subroutine

Only the decreasing Euclidean remainder and the zero register are needed
here. The arithmetic values and their widths come from the charged run.
-/

namespace CVPRelease.Pivot

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Bezout (writes)
open C5Text

theorem sign_writes (test dst : Fin 256) (m : Memory) :
    ∃ u, WritesOnly {ctl,dst.val} (Bezout.signCode test dst) m u := by
  have lit (i : ℤ) : WritesOnly {ctl,dst.val} (block [.const dst i]) m
      (evalBlock [.const dst i] m) := by
    apply WritesOnly.block
    · simp [Named.Op.lower]
    · simp [writesIn, Named.Op.lower, bank, Op.writeAddress]
  by_cases h : 0 < m test.val
  · exact ⟨_, WritesOnly.ifPos h (lit (-1))⟩
  · exact ⟨_, WritesOnly.ifNonpos h (by simp) (lit 1)⟩

private theorem euclid_writes (k : ℕ) (m : Memory) (hz : m 40 = 0) (hk : (m 30).toNat ≤ k) :
    ∃ v, WritesOnly writes Euclid.code m v := by
  induction k using Nat.strong_induction_on generalizing m with
  | ind k ih =>
    by_cases on : 0 < m 30
    · let u := evalBlock Euclid.updateRows m
      have path : WritesOnly writes (block Euclid.updateRows) m u := by
        apply WritesOnly.block
        · simp [Euclid.updateRows, Named.Op.lower]
        · simp [Euclid.updateRows, writesIn, writes, Named.Op.lower, bank, Op.writeAddress]
      have zero : (u.update ctl 1) 40 = 0 := by
        simp [u, Euclid.updateRows, evalBlock, Named.Op.lower, bank, Op.eval,
          Finsupp.update_apply, show ctl = 256 from rfl, hz]
      have rem : (u.update ctl 1) 30 = m 33 % m 30 := by
        simp [u, Euclid.updateRows, evalBlock, Named.Op.lower, bank, Op.eval,
          Finsupp.update_apply, show ctl = 256 from rfl, hz]
      have lt : ((u.update ctl 1) 30).toNat < k := by
        rw [rem]
        have := Int.emod_lt_of_pos (m 33) on
        omega
      obtain ⟨v,hv⟩ := ih _ lt _ zero le_rfl
      exact ⟨v, WritesOnly.whileMore (r := 30) on (by simp [writes]) path hv⟩
    · exact ⟨_, WritesOnly.whileDone (r := 30) on (by simp [writes])⟩

theorem bezout_writes (m : Memory) : ∃ v, WritesOnly writes Bezout.code m v := by
  let b := evalBlock Bezout.tests m
  have start : WritesOnly writes (block Bezout.tests) m b := by
    apply WritesOnly.block
    · simp [Bezout.tests, Named.Op.lower]
    · simp [Bezout.tests, writesIn, writes, Named.Op.lower, bank, Op.writeAddress]
  obtain ⟨c,hc⟩ := sign_writes 36 41 b
  obtain ⟨d,hd⟩ := sign_writes 37 42 c
  let e := evalBlock Bezout.initRows d
  have init : WritesOnly writes (block Bezout.initRows) d e := by
    apply WritesOnly.block
    · simp [Bezout.initRows, Named.Op.lower]
    · simp [Bezout.initRows, writesIn, writes, Named.Op.lower, bank, Op.writeAddress]
  have hz : e 40 = 0 := by
    have dz : d 40 = 0 := (hd.frame 40 (by decide)).trans ((hc.frame 40 (by decide)).trans
      (by simp [b, Bezout.tests, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply]))
    simp [e, Bezout.initRows, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply, dz]
  obtain ⟨u,hu⟩ := euclid_writes _ e hz le_rfl
  have last : WritesOnly writes (block Bezout.finish) u (evalBlock Bezout.finish u) := by
    apply WritesOnly.block
    · simp [Bezout.finish, Named.Op.lower]
    · simp [Bezout.finish, writesIn, writes, Named.Op.lower, bank, Op.writeAddress]
  have sc := hc.mono (F := writes) (by intro i hi; simp [writes] at *; omega)
  have sd := hd.mono (F := writes) (by intro i hi; simp [writes] at *; omega)
  exact ⟨_, start.seq (sc.seq (sd.seq (init.seq (hu.seq last))))⟩

#print axioms bezout_writes

end CVPRelease.Pivot
