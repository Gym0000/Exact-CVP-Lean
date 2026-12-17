import ExactCVP.ReleaseClipRAMBranch

/-! # Exact clipping over the original matrix -/

namespace CVPRelease.ClipRAM

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun)

open Chunks (blockLog indirect)
open Edge (Observed Log loopLog)
open ScoreRAM (Traced)

variable {W : Window} {s y : Memory} {p q r m n u w : ℕ} {e : ℤ}
  {A : Spec.Basis m n} {X : IntTable m n} {z : Spec.Coeff n}

def applyLog (p q r : ℕ) (X : IntTable m n) (z : Spec.Coeff n) (keep : Bool) : Log :=
  ScoreRAM.scoreLog p q r X 0 z ++ ([none] ++ branchLog r n keep)

def clipLog (p q r u : ℕ) (X : IntTable m n) (z : Spec.Coeff n) (keep : Bool) : Log :=
  setupLog q m u ++ applyLog p q r X z keep

/-- All three arithmetic results refer to the entry vector, including
on the path that overwrote it. The threshold is still available for reuse. -/
structure Clipped (p q r u w : ℕ) (e : ℤ) (A : Spec.Basis m n) (X : IntTable m n)
    (z : Spec.Coeff n) (y : Memory) : Prop where
  args : Args p q r m n u e y
  matrix : TableAt y p X
  init : Initialized q m u e y
  output : RowAt y r (Moves.clip A u z)
  fits : Fits w (Moves.clip A u z)
  score : y 220 = ScoreRAM.score X 0 z
  diff : y 222 = y 220 - y 221
  accepted : y 222 ≤ 0 ↔ Moves.inside A u z = true
  scoreWidth : bits (y 220) ≤ ScoreRAM.scoreWidth w m n
  limitWidth : bits (y 221) ≤ 2*(w+(u+1))
  diffWidth : bits (y 222) ≤ width w m n u

theorem apply_exact (lay : Layout W p q r m n) (h : Input p q r u e X z s)
    (scaled : Scaled A X e) (hx : FitsTable w X) (hz : Fits w z) (he : bits e ≤ w)
    (wide : width w m n u ≤ (W.env 0).width) (init : Initialized q m u e s) :
    ∃ a, Traced W applyText s a (applyTicks m n (Moves.inside A u z)) (applyWrites r n)
      (applyLog p q r X z (Moves.inside A u z)) ∧ Clipped p q r u w e A X z a := by
  have room := lay.toLayout.room
  have high := lay.zHigh
  have sw : ScoreRAM.scoreWidth w m n ≤ (W.env 0).width := by unfold width at wide; omega
  have input : ScoreRAM.ScoreInput p q r X 0 z s :=
    ⟨h.args.toArgs, h.matrix, init.target, h.coeff⟩
  obtain ⟨a, call, result⟩ := ScoreRAM.score_exact lay.toLayout input hx (fits_zero m w) hz sw
  have limit := (call.frame 221 (by decide)).trans init.limit
  obtain ⟨b, cmp, diff, word⟩ := compare_exact room result.value limit hx hz he wide
  have cols := (cmp.frame 211 (by decide)).trans result.input.args.cols
  have ptr := (cmp.frame 214 (by decide)).trans result.input.args.coeff
  have row : RowAt b r z := fun i =>
    (cmp.frame _ (by rw [Finset.mem_singleton]; omega)).trans (result.input.zs i)
  have test : b 222 ≤ 0 ↔ Moves.inside A u z = true := by
    rw [diff, sub_nonpos, scaled.le_iff]
  obtain ⟨c, branch, out⟩ := branch_exact high lay.zEnd cols ptr row test word
  have sc : ScoreRAM.scoreWrites ⊆ applyWrites r n :=
    Finset.subset_union_left.trans (Finset.subset_insert ..)
  have cc : ({222} : Finset ℕ) ⊆ applyWrites r n :=
    Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)
  have bc : zeroWrites r n ⊆ applyWrites r n := by
    intro i hi
    rw [mem_zero] at hi
    rw [mem_apply]
    omega
  have path := (call.enlarge sc).seq ((cmp.enlarge cc).seq (branch.enlarge bc))
  have sub : applyWrites r n ⊆ writes q r m n := Finset.subset_union_right
  have fr := path.frame.mono sub
  have still := init.keep lay.vHigh high lay.qr path.frame
  have val := (branch.frame 220 (by rw [mem_zero]; omega)).trans
    ((cmp.frame 220 (by decide)).trans result.value)
  have delta := branch.frame 222 (by rw [mem_zero]; omega)
  refine ⟨c, path, h.args.keep lay fr, h.matrix_kept lay fr, still, out, fits_clip hz A u,
    val, ?_, delta.symm ▸ test, ?_, ?_, ?_⟩
  · rw [delta, diff, val, still.limit]
  · rw [val]
    exact ScoreRAM.score_bits hx (fits_zero m w) hz
  · rw [still.limit]
    exact threshold_bits he u
  · rw [delta, diff]
    exact diff_bits hx hz he u

theorem apply_run (lay : Layout W p q r m n) (h : Input p q r u e X z s)
    (scaled : Scaled A X e) (hx : FitsTable w X) (hz : Fits w z) (he : bits e ≤ w)
    (wide : width w m n u ≤ (W.env 0).width) (init : Initialized q m u e s) :
    Runs W applyText s (applyTicks m n (Moves.inside A u z)) (applyWrites r n)
      (Clipped p q r u w e A X z) := by
  obtain ⟨_, path, result⟩ := apply_exact lay h scaled hx hz he wide init
  exact path.runs result

theorem clip_exact (lay : Layout W p q r m n) (h : Input p q r u e X z s)
    (scaled : Scaled A X e) (hx : FitsTable w X) (hz : Fits w z) (he : bits e ≤ w)
    (wide : width w m n u ≤ (W.env 0).width) :
    ∃ a, Traced W clipText s a (ticks m n u (Moves.inside A u z)) (writes q r m n)
      (clipLog p q r u X z (Moves.inside A u z)) ∧ Clipped p q r u w e A X z a := by
  obtain ⟨a, prep, init⟩ := setup_exact lay.vHigh lay.vEnd h.args.rows h.args.target
    h.args.scale h.args.exponent he (by unfold width at wide; omega)
  obtain ⟨b, path, result⟩ := apply_exact lay (h.setup lay prep.frame) scaled hx hz he wide init
  exact ⟨b, (prep.enlarge Finset.subset_union_left).seq (path.enlarge Finset.subset_union_right),
    result⟩

theorem clip_run (lay : Layout W p q r m n) (h : Input p q r u e X z s)
    (scaled : Scaled A X e) (hx : FitsTable w X) (hz : Fits w z) (he : bits e ≤ w)
    (wide : width w m n u ≤ (W.env 0).width) :
    Runs W clipText s (ticks m n u (Moves.inside A u z)) (writes q r m n)
      (Clipped p q r u w e A X z) := by
  obtain ⟨_, path, result⟩ := clip_exact lay h scaled hx hz he wide
  exact path.runs result

theorem clip_contract (lay : Layout W p q r m n) (h : Input p q r u e X z s)
    (scaled : Scaled A X e) (hx : FitsTable w X) (hz : Fits w z) (he : bits e ≤ w)
    (wide : width w m n u ≤ (W.env 0).width) :
    Runs W clipText s (budget m n u) (writes q r m n) (fun y =>
      Clipped p q r u w e A X z y ∧ SameOutside (writes q r m n) s y ∧
      RowAt y r (Moves.clip A u z)) ∧
    PrefixIn clipText s (ticks m n u (Moves.inside A u z)) (writes q r m n) ∧
    Observed clipText s (clipLog p q r u X z (Moves.inside A u z)) := by
  obtain ⟨a, path, result⟩ := clip_exact lay h scaled hx hz he wide
  exact ⟨⟨a, _, path.steps, ticks_le .., ⟨result, path.frame, result.output⟩, path.frame, path.writes⟩,
    path.writes, path.accesses⟩

#print axioms apply_run
#print axioms apply_exact
#print axioms clip_exact
#print axioms clip_run
#print axioms clip_contract

end CVPRelease.ClipRAM
