import ExactCVP.ReleaseCutGramStage

/-!
# An exact physical prefix of the Gram calculation

The loop invariant distinguishes the number of visits remaining from
the length of the active suffix. The induction starts at an arbitrary
cut, so the proof also applies to a resumed loop.
-/

namespace CVPRelease.CutGram

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column Data)
open GramRAM
open Edge (ExactRun)
open LinftySVP.Algorithm renaming bits → ramBits, Memory → Mem

variable {W : Window} {s u : Mem} {p q m n w k i l : ℕ} {A : Data m n} {t : Column m}

/-- The only extra input is the visit count. -/
structure CutInput (p q : ℕ) (A : Data m n) (t : Column m) (k : ℕ) (s : Mem) : Prop
    extends FullInput p q A t s where
  visits : s 217 = (k : ℤ)

/-- Both the frozen and the active columns belong to this same snapshot. -/
structure Stopped (p q : ℕ) (A : Data m n) (t : Column m) (k : ℕ) (u : Mem) : Prop where
  final : Snapshot p q A t (GramCore.run A t k) k u
  exhausted : u 217 = 0
  control : u ctl = 1

theorem init_exact (lay : GramLayout W p q m n) (input : CutInput p q A t k s)
    (small : Small w A t) (width : w ≤ (W.env 0).width) :
    ∃ a, ExactRun W copyText s a (copyTicks m n) (copyWrites p m n) ∧
      Snapshot p q A t (GramCore.run A t 0) 0 a ∧ a 217 = (k : ℤ) := by
  obtain ⟨a, path, ready⟩ := copy_exact lay input.toFullInput small width
  have hp := lay.pLow
  exact ⟨a, path, ready.start, (path.frame _ (by
    rw [copyWrites, Finset.mem_union, mem_copyLocal, mem_rg]
    omega)).trans input.visits⟩

theorem control_mem (p m n : ℕ) : ctl ∈ loopWrites p m n :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _
    (mem_stageLocal.mpr (.inr (.inr (.inr rfl)))))

/-- The failed test writes the compiler control word and leaves both
pointers, the scale and the unprocessed suffix count unchanged. -/
theorem exit_exact (lay : GramLayout W p q m n)
    (input : Snapshot p q A t (GramCore.run A t k) k s) (zero : s 217 = 0) :
    ∃ u, ExactRun W loopText s u 3 (loopWrites p m n) ∧ Stopped p q A t k u := by
  have off : ¬ 0 < s 217 := by omega
  have word : ramBits (s 217) ≤ (W.env 0).width := by rw [zero]; exact Nat.zero_le _
  have hc := control_mem p m n
  refine ⟨_, ⟨Steps.whileDone (r := 217) off lay.room word,
    (SameOutside.refl _ s).update hc 1, prefixIn_whileDone (r := 217) off hc⟩,
    input.control lay, ?_, by simp⟩
  simp [show ctl = 256 from rfl, Finsupp.update_apply, zero]

/-- Starting just before pivot i, take exactly l visits, with i+l=k.
The loop test, transfer back to the test and exit are all charged. -/
theorem loop_exact (lay : GramLayout W p q m n) (wide : AtCuts W A t)
    (hk : k ≤ n) (l i : ℕ) (total : i+l = k)
    (input : Snapshot p q A t (GramCore.run A t i) i s) (num : s 217 = (l : ℤ)) :
    ∃ u, ExactRun W loopText s u (loopTicks m (n-k) l) (loopWrites p m n) ∧
      Stopped p q A t k u := by
  induction l generalizing s i with
  | zero =>
    have eq : i = k := by omega
    subst i
    exact exit_exact lay input (by simpa using num)
  | succ l ih =>
    let j : Fin n := ⟨i, by omega⟩
    have on : 0 < s 217 := by omega
    have word : ramBits (s 217) ≤ (W.env 0).width := by
      rw [num]
      exact address_word ((show l+1 ≤ n by omega).trans lay.count)
    obtain ⟨a, step, next, left⟩ := body_exact lay wide j (total.le.trans hk) input num
    have back : (a.update ctl 1) 217 = (l : ℤ) := by
      simp [show ctl = 256 from rfl, Finsupp.update_apply, left]
    obtain ⟨u, tail, done⟩ := ih (i+1) (by omega) (next.control lay) back
    have hc := control_mem p m n
    rw [loopTicks, show n-k+(l+1) = n-j.val by dsimp [j]; omega]
    exact ⟨u, ⟨Steps.whileMore (r := 217) on lay.room word step.steps tail.steps,
      (step.frame.update hc 1).trans tail.frame,
      prefixIn_whileMore (r := 217) on hc step.steps step.writes tail.writes⟩, done⟩

/-- Compose the actual copy and the variable-duration loop. -/
theorem cut_of_stages (lay : GramLayout W p q m n) (input : CutInput p q A t k s)
    (hk : k ≤ n) (small : Small w A t) (width : w ≤ (W.env 0).width) (wide : AtCuts W A t) :
    ∃ u, ExactRun W cutText s u (ticks m n k) (writes p m n) ∧ Stopped p q A t k u := by
  obtain ⟨a, init, start, num⟩ := init_exact lay input small width
  obtain ⟨u, path, done⟩ := loop_exact lay wide hk k 0 (Nat.zero_add k) start num
  have sub := Finset.Subset.trans (copy_sub_full p m n) (Finset.subset_insert 217 _)
  exact ⟨u, (init.enlarge sub).seq (path.enlarge (loop_sub p m n)), done⟩

structure Computed (p q w : ℕ) (A : Data m n) (t : Column m) (k : ℕ) (u : Mem) : Prop
    extends Stopped p q A t k u where
  magnitude : ScaleFits (GramActual.field m n w) (GramCore.run A t k)
  positive : 0 < u 214

theorem input_width (wide : 3*GramActual.field m n w ≤ W.width) : w ≤ (W.env 0).width := by
  rw [GramActual.field_eq] at wide
  simp only [Window.env]
  omega

/-- Uniform determinant bounds suffice at all cuts, including the output. -/
theorem cut_exact (lay : GramLayout W p q m n) (input : CutInput p q A t k s)
    (hk : k ≤ n) (ind : LinearIndependent ℚ (GramCore.basis A).col) (small : Small w A t)
    (wide : 3*GramActual.field m n w ≤ W.width) :
    ∃ u, ExactRun W cutText s u (ticks m n k) (writes p m n) ∧ Computed p q w A t k u := by
  obtain ⟨u, path, done⟩ := cut_of_stages lay input hk small (input_width wide)
    (GramActual.stages ind small wide)
  refine ⟨u, path, done, GramActual.fits ind small k, ?_⟩
  rw [done.final.denom]
  exact (GramInteger.run_correct ind t hk).positive ind

theorem cut_runs (lay : GramLayout W p q m n) (input : CutInput p q A t k s)
    (hk : k ≤ n) (ind : LinearIndependent ℚ (GramCore.basis A).col) (small : Small w A t)
    (wide : 3*GramActual.field m n w ≤ W.width) :
    Runs W cutText s (ticks m n k) (writes p m n) (Computed p q w A t k) := by
  obtain ⟨_, path, done⟩ := cut_exact lay input hk ind small wide
  exact path.runs done

/-- Direct memory observations, including every earlier pivot and the target. -/
theorem Stopped.read (h : Stopped p q A t k u) :
    u 214 = (GramCore.run A t k).denom ∧
    Edge.TableAt u p (GramCore.run A t k).cols ∧
    Edge.RowAt u (p+n*m) (GramCore.run A t k).target ∧
    u 211 = ((p+k*m : ℕ) : ℤ) ∧ u 212 = ((q+k*m : ℕ) : ℤ) ∧
    u 216 = ((n-k : ℕ) : ℤ) ∧ u 217 = 0 ∧ Packed u q A t :=
  ⟨h.final.denom, h.final.ys.col, h.final.ys.target, h.final.pivot, h.final.original,
    h.final.count, h.exhausted, h.final.xs⟩

#print axioms init_exact
#print axioms exit_exact
#print axioms loop_exact
#print axioms cut_of_stages
#print axioms cut_exact
#print axioms cut_runs
#print axioms Stopped.read
end CVPRelease.CutGram
