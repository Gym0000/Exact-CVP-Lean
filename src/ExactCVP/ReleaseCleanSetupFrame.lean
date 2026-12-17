import ExactCVP.ReleaseCleanSetupPlaced

/-! # Frames for all prefixes, including the setup and the checked copy -/

namespace CVPRelease.CleanSetup

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU,
  run → execute, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open Spec (Basis Coeff)
open Represent (Scaled Phase phase_run)
open CleanList (representatives)

variable {D : Descriptor} {m n u w L k : ℕ} {W : Window}
  {X : IntTable m n} {V : Fin m → ℤ} {xs : List (Coeff n)}
  {A : Basis m n} {t : Fin m → ℚ} {v y : Mem} {s z : CPU} {P : Prog}

theorem exact_zone {i : ℕ} (hi : 256 < i)
    (fit : Represent.Fits w X V xs) (scale : Scaled A t D.e X V)
    (mem : i ∈ exactWrites D A t X V xs) :
    D.free ≤ i ∧ i < nextFree D xs.length n := by
  have start : D.free ≤ (bases D xs.length n).dest := by
    simp only [bases, Nat.add_assoc]
    exact Nat.le_add_right ..
  have hs : Edge.Fits (ScoreRAM.scoreWidth w m n) (ScoreRAM.scores X V xs.get) :=
    fun j => ScoreRAM.score_bits fit.matrix fit.target (fit.rows j)
  rw [exactWrites, Finset.mem_union, CleanJoint.writes_eq, Finset.mem_union] at mem
  simp only [nextFree, dst, params]
  rcases mem with low | rep | tail
  · exact False.elim (setup_away (.inl hi) low)
  · rcases Finset.mem_union.mp rep with sel | copy
    · have := scratch_bounds (Represent.select_high hs hi sel)
      omega
    · have used : i ∈ rg (bases D xs.length n).dest ((Represent.ids X V xs).length*n) :=
        Classical.byContradiction fun h => Represent.no_copyWrites hi h copy
      rw [mem_rg] at used
      have := Nat.mul_le_mul_right n (Represent.ids_le (X := X) (V := V) xs)
      omega
  · have used := CleanJoint.later_sub hi (Represent.ids_le xs)
      (CleanJoint.winner_count (c := params D xs.length n) scale xs) tail
    simp only [CleanJoint.spare, dst, params, Finset.mem_union, mem_rg] at used
    omega

theorem Placed.zone (p : Placed L D A t X V xs P s z k) {i : ℕ} (hi : 256 < i)
    (mem : i ∈ writes D A t X V xs) : D.free ≤ i ∧ i < nextFree D xs.length n := by
  have used := (Finset.mem_union.mp mem).resolve_left (limit_away hi)
  exact exact_zone (D := limited D xs.length) hi p.input.fits p.scale used

/-- In particular the address returned in 248 has never been written. -/
theorem Placed.outside (p : Placed L D A t X V xs P s z k) {j : ℕ} {b : CPU}
    (le : j ≤ k) (hb : b ∈ (execute P j s).support) (i : ℕ) (hi : 256 < i)
    (away : i < D.free ∨ nextFree D xs.length n ≤ i) : b.mem i = s.mem i := by
  apply p.phase.path.prefixFrame j le b hb
  intro mem
  have := p.zone hi mem
  omega

theorem Placed.tail (p : Placed L D A t X V xs P s z k) {j : ℕ} {b : CPU}
    (le : j ≤ k) (hb : b ∈ (execute P j s).support) (i : ℕ)
    (lo : (answer D A t xs).length*n ≤ i) (hi : i < xs.length*n) :
    b.mem (dst D xs.length n+i) = s.mem (dst D xs.length n+i) := by
  let d := limited D xs.length
  let c := params d xs.length n
  have l := p.high.limitedHigh.layout (W := arena D xs.length m n s.mem) le_rfl
  have high : 256 < dst D xs.length n+i := by
    have h : 258 ≤ dst D xs.length n := l.split.dstHigh
    omega
  have hs := p.input.fits.scores (CleanJoint.score_width (W := arena D xs.length m n s.mem)
    (c := c) width_joint)
  have mem : dst D xs.length n+i ∈ rg (dst d xs.length n) (xs.length*n) := by
    change _ ∈ rg (dst D xs.length n) _
    rw [mem_rg]; omega
  apply p.phase.path.prefixFrame j le b hb
  intro bad
  have bad' := (Finset.mem_union.mp ((Finset.mem_union.mp bad).resolve_left
    (limit_away high))).resolve_left (setup_away (.inl high))
  have used := (CleanJoint.spare_writes l hs p.scale p.qpos (Finset.mem_union_right _ mem)).mp bad'
  have count := CleanJoint.winner_count (c := c) p.scale xs
  rcases used with score | ids | payload
  · exact Finset.disjoint_right.mp l.split.scoreOut mem (CleanJoint.subrange count score)
  · exact Finset.disjoint_right.mp l.split.idsOut mem (CleanJoint.subrange count ids)
  · change _ ∈ rg (dst D xs.length n) ((answer (limited D xs.length) A t xs).length*n) at payload
    rw [limited_answer p.scale, mem_rg] at payload
    omega

theorem Placed.resident (p : Placed L D A t X V xs P s z k) {j : ℕ} {b : CPU}
    (le : j ≤ k) (hb : b ∈ (execute P j s).support) :
    Edge.TableAt b.mem D.matrix X ∧ Edge.RowAt b.mem D.target V ∧
    Edge.TableAt b.mem D.source xs.get := by
  have keep (i : ℕ) (mem : i ∈ Represent.sources (bases D xs.length n) xs.length m n) :=
    p.outside le hb i (by have := (p.high.inputs mem).1; omega) (.inl (p.high.inputs mem).2)
  refine ⟨fun i j => (keep _ ?_).trans (p.input.matrix i j),
    fun i => (keep _ ?_).trans (p.input.target i),
    fun i j => (keep _ ?_).trans (p.input.source i j)⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Edge.row_mem D.matrix i j))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_rg.mpr (by simp only [bases]; omega)))
  · exact Finset.mem_union_right _ (Edge.row_mem D.source i j)

theorem Placed.during (p : Placed L D A t X V xs P s z k) {j : ℕ} {b : CPU}
    (le : j ≤ k) (hb : b ∈ (execute P j s).support) :
    b.halted = false ∧ s.time ≤ b.time ∧
    b.time ≤ s.time + timeBound D xs.length m n (dataWidth D xs.length m n s.mem) L ∧
    SameOutside (writes D A t X V xs) s.mem b.mem := by
  obtain ⟨r, hr, rest⟩ := LinftySVP.Algorithm.run_support_extend P s b le hb
  rw [p.phase.path.path, PMF.mem_support_pure_iff] at hr
  subst r
  refine ⟨?_, (FasterSVP.RAM.run_mono P _ s b hb).1,
    (FasterSVP.RAM.run_mono P _ b z rest).1.trans p.charge, p.phase.path.prefixFrame j le b hb⟩
  cases stop : b.halted with
  | false => rfl
  | true =>
    rw [LinftySVP.Algorithm.run_halted P _ _ stop, PMF.mem_support_pure_iff] at rest
    have live := p.phase.path.live
    rw [rest, stop] at live
    contradiction

#print axioms Placed.zone
#print axioms Placed.outside
#print axioms Placed.tail
#print axioms Placed.resident
#print axioms Placed.during

end CVPRelease.CleanSetup
