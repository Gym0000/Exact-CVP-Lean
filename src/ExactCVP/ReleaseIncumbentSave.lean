import ExactCVP.ReleaseIncumbentScore

/-! # Physical minimum update with a strict comparison -/

namespace CVPRelease.Incumbent

open CVP.Checks.AVW.Minimum (Coord)
open CVP.Checks.AVW.Vectors (TripleIndex)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)

variable {a b c d T X Y Z w : ℕ} {W : Window} {m u : Memory}
    {J : Split.IntInput a b c d} {g : Split.BlockId a b c T}
    {p : TripleIndex a b c} {q : Option (TripleIndex a b c)} {o : Option (Coord T)}

/-- On a losing candidate, including ties, even the *prefix* write set
excludes the cache. -/
def saveSet (J : Split.IntInput a b c d) (q : Option (TripleIndex a b c))
    (p : TripleIndex a b c) : Finset ℕ :=
  match q with
  | none => writes
  | some t => if J.cost t ≤ J.cost p then scratch else writes

theorem save_bounds (J : Split.IntInput a b c d) (q : Option (TripleIndex a b c))
    (p : TripleIndex a b c) :
    scratch ⊆ saveSet J q p ∧ saveSet J q p ⊆ writes := by
  cases q with
  | none => exact ⟨scratch_sub, Finset.Subset.refl _⟩
  | some t =>
    rw [saveSet]
    split
    · exact ⟨Finset.Subset.refl _, scratch_sub⟩
    · exact ⟨scratch_sub, Finset.Subset.refl _⟩

theorem install_exact (lay : Layout W a b c d T X Y Z w) (fits : Fits J w)
    (hp : Lifted p m) (key : m 22 = J.cost p) :
    ∃ u, ExactRun W (block installOps) m u 5 writes ∧ Cached J (some p) u := by
  have room := lay.room
  have wi : addressBits p.1.val ≤ (W.env 0).width := address_word (p.1.isLt.le.trans lay.al)
  have wj : addressBits p.2.1.val ≤ (W.env 0).width := address_word (p.2.1.isLt.le.trans lay.bl)
  have wk : addressBits p.2.2.val ≤ (W.env 0).width := address_word (p.2.2.isLt.le.trans lay.cl)
  have wc := (fits.cost_bits p).trans (Nat.le_of_succ_le lay.width)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W installOps m := by
    simp [installOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, hp.x, hp.y, hp.z, key,
      one, wi, wj, wk, wc]
    omega
  have dest : writesIn writes installOps m := by
    simp [installOps, writesIn, Named.Op.lower, Op.writeAddress, mem_writes]
  refine ⟨_, ExactRun.ofBlock _ safe dest, ?_⟩
  simp [installOps, Cached, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    hp.x, hp.y, hp.z, key]

theorem compare_exact {t : TripleIndex a b c} (lay : Layout W a b c d T X Y Z w)
    (fits : Fits J w) (hp : Lifted p m) (key : m 22 = J.cost p)
    (old : Cached J (some t) m) :
    ∃ u, ExactRun W compareText m u (if J.cost t ≤ J.cost p then 4 else 7)
        (saveSet J (some t) p) ∧ Cached J (Split.prefer J.cost (some t) (some p)) u := by
  have room := lay.room
  have oldKey : m 145 = J.cost t := old.2.2.2.2
  have wt := fits.cost_bits t
  have wp := fits.cost_bits p
  have wide := lay.width
  have safe : safeBlock W difference m := by
    simp [difference, safeBlock, safeOp, Named.Op.lower, Op.instruction,
      memoryAddresses, operands, key, oldKey]
    omega
  have dest : writesIn work difference m := by
    simp [difference, writesIn, Named.Op.lower, Op.writeAddress, mem_work]
  let s := evalBlock difference m
  have first : ExactRun W (block difference) m s 1 work := ExactRun.ofBlock _ safe dest
  have sub : s 23 = J.cost t - J.cost p := by
    simp [s, difference, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, key, oldKey]
  have ok : bits (s 23) ≤ (W.env 0).width := sub.symm ▸ (bits_sub_bound _ _ wt wp).trans wide
  rw [saveSet, Split.prefer]
  split
  · have off : ¬0 < s 23 := by omega
    have skip := nonpositive (r := r[23]) (yes := block installOps)
      (skip_exact W scratch s) off room ok (by decide)
    have path := (first.enlarge work_sub).seq skip
    exact ⟨_,path,old.keep path.frame⟩
  · have on : 0 < s 23 := by omega
    have wk : s 22 = J.cost p := by simp [s, difference, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, key]
    obtain ⟨u,put,saved⟩ := install_exact lay fits (hp.keep first.frame) wk
    have go := positive (r := r[23]) (no := .skip) put on room ok
    exact ⟨u,(first.enlarge (work_sub.trans scratch_sub)).seq go,saved⟩

/-- An empty cache goes directly to installation, without using the
difference instruction. The entire cache can have unbounded old data. -/
theorem save_exact (lay : Layout W a b c d T X Y Z w) (fits : Fits J w)
    (hp : Lifted p m) (key : m 22 = J.cost p) (old : Cached J q m) :
    ∃ u, ExactRun W saveText m u (saveTicks J.cost q p) (saveSet J q p) ∧
      Cached J (Split.prefer J.cost q (some p)) u := by
  cases q with
  | none =>
    change m 141 = 0 at old
    have off : ¬0 < m 141 := by omega
    have wide : bits (m 141) ≤ (W.env 0).width := by rw [old]; exact Nat.zero_le _
    obtain ⟨u,put,saved⟩ := install_exact lay fits hp key
    have path := nonpositive (r := r[141]) (yes := compareText) put off lay.room wide (by decide)
    exact ⟨_, path, saved.keep ((SameOutside.refl scratch u).update (by decide) 1)⟩
  | some t =>
    have flag : m 141 = 1 := old.1
    have on : 0 < m 141 := by omega
    have wide : bits (m 141) ≤ (W.env 0).width := by rw [flag]; exact Writer.word_one W
    obtain ⟨u,path,done⟩ := compare_exact lay fits hp key old
    have go := positive (r := r[141]) (no := block installOps) path on lay.room wide
    refine ⟨u,?_,done⟩
    rw [saveTicks]
    by_cases h : J.cost t ≤ J.cost p <;> simpa [h, saveText] using go

#print axioms install_exact
#print axioms compare_exact
#print axioms save_exact

end CVPRelease.Incumbent
