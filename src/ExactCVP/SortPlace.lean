import ExactCVP.SortLoop
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

/-- A scatter round writes exactly one cursor and one index slot outside
    scratch. Its reads are bounded even when the output slots are arbitrary. -/
theorem sortScatter_step {w : Window} {m : Memory} {src dst C j c pos : ℕ}
    (high : 257 < src) (sep : src+j < dst) (hc : c < C)
    (top : dst+C+C+pos < w.hi)
    (buckets : m 204 = (C : ℤ)) (sp : m 220 = (src : ℤ)) (dp : m 221 = (dst : ℤ))
    (key : m (src+j) = (c : ℤ))
    (cursor : m (dst+C+c) = ((pos+1 : ℕ) : ℤ)) (regs : SortRegs m (j+1) 0) :
    Runs w (block sortScatterOps) m 11 (temps ∪ {dst+C+c, dst+C+C+pos})
      (fun z => SortRegs z j 0 ∧ z (dst+C+c) = (pos : ℤ) ∧ z (dst+C+C+pos) = (j : ℤ)) := by
  obtain ⟨cnt, unit, zero⟩ := regs
  have pa : ((src : ℤ) + j).toNat = src+j := by omega
  have pb : ((dst : ℤ) + C + c).toNat = dst+C+c := by omega
  have pc : ((dst : ℤ) + C + C + pos).toNat = dst+C+C+pos := by omega
  have na (a : ℕ) (ha : a ≤ 256) : src+j ≠ a := by omega
  have nb (a : ℕ) (ha : a ≤ 256) : dst+C+c ≠ a := by omega
  have nr (a : ℕ) (ha : a ≤ 256) : a ≠ dst+C+c := by omega
  have ns (a : ℕ) (ha : a ≤ 256) : a ≠ dst+C+C+pos := by omega
  have diff : dst+C+c ≠ dst+C+C+pos := by omega
  apply Runs.block
  · simp [sortScatterOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, cnt, unit, buckets, sp, dp,
      pa, pb, pc, na, nb, nr, key, cursor]
    repeat' apply And.intro
    all_goals first | exact sortWord (by omega) (by omega) | exact address_word (by omega) | omega
  · simp [sortScatterOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval,
      Finsupp.update_apply, cnt, unit, buckets, sp, dp, pa, pb, pc, na, nb, nr, key, cursor]
  · simp [SortRegs, sortScatterOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      cnt, unit, zero, buckets, sp, dp, pa, pb, pc, na, nb, nr, ns, diff, key, cursor]

theorem sortTwoCells {a b p n : ℕ} (al : p ≤ a) (ah : a < p+n)
    (bl : p ≤ b) (bh : b < p+n) :
    temps ∪ {a, b} ⊆ temps ∪ rg p n := by
  apply Finset.union_subset_union (Finset.Subset.refl _)
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_rg]
  exact ⟨⟨al, ah⟩, bl, bh⟩

theorem sortUntouched {m z : Memory} {a b d : ℕ} (fr : SameOutside (temps ∪ {a, b}) m z)
    (hi : 256 < d) (na : d ≠ a) (nb : d ≠ b) : z d = m d := by
  apply fr
  simp only [Finset.mem_union, mem_temps, Finset.mem_insert, Finset.mem_singleton]
  omega

end Pilot.B
