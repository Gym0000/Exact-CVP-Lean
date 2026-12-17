import ExactCVP.ReleasePivotTrace

/-!
# Store addresses in the two initialization passes

The first pass overwrites the full matrix. The second uses stride `d+1`.
The memory present before either pass is arbitrary.
-/

namespace CVPRelease.Pivot

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Identity (writes)
open LinftySVP.Layered.Main.Impl.ReduceBasis.StridedFill (Header)
open C5Text

private theorem fill_writes {p d n s : ℕ} {v : ℤ} {m : Memory}
    (above : 257 < p) (inside : ∀ i < n, p + i*s < p + d*d)
    (head : Header m p s v) (rank : m 50 = d) (count : m 73 = n) :
    ∃ u, WritesOnly (writes p d) StridedFill.code m u ∧ Header u p s v ∧ u 50 = d := by
  let I (j : ℕ) (t : Memory) := j ≤ n ∧ t 73 = j ∧ Header t p s v ∧ t 50 = d
  have stable {j t} (e : I j t) : I j (t.update ctl 1) := by
    obtain ⟨le,c,⟨rb,rs,rv,ro⟩,rd⟩ := e
    refine ⟨le,?_,⟨?_,?_,?_,?_⟩,?_⟩
    all_goals simpa [Finsupp.update_apply,show ctl = 256 from rfl]
  have body {j t} (e : I (j+1) t) :
      ∃ u, WritesOnly (writes p d) (block StridedFill.ops) t u ∧ I j u := by
    obtain ⟨lim,c,⟨rb,rs,rv,ro⟩,rd⟩ := e
    have cap := inside j lim
    have addr : ((p : ℤ) + j*s).toNat = p + j*s := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast]
    have step : WritesOnly (writes p d) (block StridedFill.ops) t (evalBlock StridedFill.ops t) := by
      apply WritesOnly.block
      · simp [StridedFill.ops, Named.Op.lower]
      · simp [StridedFill.ops, writesIn, writes, Named.Op.lower, bank, Op.writeAddress,
          Op.eval, Finsupp.update_apply, c, rb, rs, ro, addr]
        omega
    refine ⟨_,step,by omega,?_,⟨?_,?_,?_,?_⟩,?_⟩
    all_goals
      simp (disch := omega) [StridedFill.ops, evalBlock, Named.Op.lower, bank, Op.eval,
        Finsupp.update_apply, ite_eq_right, c, rb, rs, rv, ro, rd, addr]
  obtain ⟨u,path,_,_,hd,hr⟩ := WritesOnly.countdown (r := 73) I
    (by simp [writes]) (fun h => h.2.1) stable body (n := n) (m := m) ⟨le_rfl,count,head,rank⟩
  exact ⟨u,path,hd,hr⟩

theorem identity_writes {p d : ℕ} {m : Memory} (above : 257 < p)
    (rank : m 50 = d) (ptr : m 52 = p) : ∃ u, WritesOnly (writes p d) Identity.code m u := by
  let a := evalBlock Identity.zeroSetup m
  have setup : WritesOnly (writes p d) (block Identity.zeroSetup) m a := by
    apply WritesOnly.block
    · simp [Identity.zeroSetup, Named.Op.lower]
    · simp [Identity.zeroSetup, writesIn, writes, Named.Op.lower, bank, Op.writeAddress]
  have init : Header a p 1 0 ∧ a 50 = d ∧ a 73 = (d*d : ℕ) := by
    refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
    all_goals simp [a, Identity.zeroSetup, evalBlock, Named.Op.lower, bank, Op.eval,
      Finsupp.update_apply, rank, ptr]
  obtain ⟨b,fill,⟨base,_,zero,one⟩,rd⟩ := fill_writes (d := d) above
    (fun i h => by simpa) init.1 init.2.1 init.2.2
  let c := evalBlock Identity.diagonalSetup b
  have diagonal : WritesOnly (writes p d) (block Identity.diagonalSetup) b c := by
    apply WritesOnly.block
    · simp [Identity.diagonalSetup, Named.Op.lower]
    · simp [Identity.diagonalSetup, writesIn, writes, Named.Op.lower, bank, Op.writeAddress]
  have diag : Header c p (d+1) 1 ∧ c 50 = d ∧ c 73 = d := by
    refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
    all_goals simp [c, Identity.diagonalSetup, evalBlock, Named.Op.lower, bank, Op.eval,
      Finsupp.update_apply, rd, base, zero, one]
  have cap (i : ℕ) (hi : i < d) : p + i*(d+1) < p + d*d := by
    have h := Nat.mul_le_mul_right d (show i + 1 ≤ d from hi)
    rw [Nat.succ_mul] at h
    rw [Nat.mul_succ]
    omega
  obtain ⟨u,finish,_⟩ := fill_writes above cap diag.1 diag.2.1 diag.2.2
  exact ⟨u, setup.seq (fill.seq (diagonal.seq finish))⟩

#print axioms identity_writes

end CVPRelease.Pivot
