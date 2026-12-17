import ExactCVP.ReleaseClipRAMHandoff

/-! # Restore the decoder descriptors after the in-place decision -/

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
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.Structured (At fragment SameOutside)

variable {P : Program} {x b : State} {H L : ℕ}
open NetTape (Plan)
variable {d v : ℕ} {plan : Plan m n} {reply : Option (Spec.Coeff n)}

theorem restore_exact (lay : FinishLayout W d v p q r m n)
    (cols : s 211 = (n : ℤ)) (oldD : s 226 = (d : ℤ)) (oldV : s 227 = (v : ℤ))
    (dest : s 214 = (r : ℤ)) :
    ∃ a, ExactRun W (block restoreOps) s a 4 switchWrites ∧ Sources d v r n a := by
  have room := lay.decoder.room
  have wd : addressBits d ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.decoder.matrixEnd)
  have wv : addressBits v ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.decoder.vectorEnd)
  have wn : addressBits n ≤ (W.env 0).width := address_word lay.decoder.cols
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W restoreOps s := by
    simp [restoreOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, cols, oldD, oldV, wd, wv, wn, one]
    omega
  have wr : writesIn switchWrites restoreOps s := by
    simp [restoreOps, writesIn, Named.Op.lower, writeAddress, switchWrites]
  have path := ExactRun.ofBlock _ safe wr
  refine ⟨_, path, ?_, (path.frame _ (by decide)).trans cols, ?_, ?_,
    (path.frame _ (by decide)).trans dest⟩
  all_goals simp [restoreOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, cols, oldD, oldV]

structure Finished (d v p q r u w : ℕ) (e : ℤ) (A : Spec.Basis m n) (X : IntTable m n)
    (z : Spec.Coeff n) (s : Memory) : Prop where
  sources : Sources d v r n s
  matrix : TableAt s p X
  init : Initialized q m u e s
  output : RowAt s r (Moves.clip A u z)
  fits : Fits (MatVec.outWidth w n) (Moves.clip A u z)
  score : s 220 = ScoreRAM.score X 0 z
  accepted : s 222 ≤ 0 ↔ Moves.inside A u z = true

def afterTicks (m n u : ℕ) (keep : Bool) := 6 + (ticks m n u keep + 4)

theorem after_exact (lay : FinishLayout W d v p q r m n)
    (src : Sources d v r n s) (h : Original p q u e X s) (row : RowAt s r z)
    (scaled : Scaled A X e) (hx : FitsTable w X) (hz : Fits (MatVec.outWidth w n) z)
    (he : bits e ≤ w) (wide : width (MatVec.outWidth w n) m n u ≤ (W.env 0).width) :
    ∃ a, ExactRun W afterText s a (afterTicks m n u (Moves.inside A u z)) (afterWrites q r m n) ∧
      Finished d v p q r u w e A X z a := by
  obtain ⟨a, before, input, oldD, oldV⟩ := switch_exact lay src h row
  have le : w ≤ MatVec.outWidth w n := by unfold MatVec.outWidth; omega
  have hx' : FitsTable (MatVec.outWidth w n) X := fun i j => (hx i j).trans le
  obtain ⟨c, clip, out⟩ := clip_exact lay.clip input scaled hx' hz (he.trans le) wide
  have := lay.clip.xHigh
  have := lay.clip.vHigh
  have := lay.clip.zHigh
  obtain ⟨b, restore, sources⟩ := restore_exact lay out.args.cols
    ((clip.frame 226 (by rw [mem_writes]; omega)).trans oldD)
    ((clip.frame 227 (by rw [mem_writes]; omega)).trans oldV) out.args.coeff
  have pre : switchWrites ⊆ afterWrites q r m n := Finset.subset_union_left
  have sub : writes q r m n ⊆ afterWrites q r m n := Finset.subset_union_right
  have path := (before.enlarge pre).seq ((clip.toExactRun.enlarge sub).seq (restore.enlarge pre))
  have eq (i : ℕ) (hi : 258 ≤ i) : b i = c i :=
    restore.frame _ (by simp only [switchWrites, Finset.mem_insert, Finset.mem_singleton]; omega)
  exact ⟨b, path, sources, fun i j => (eq _ (by omega)).trans (out.matrix i j),
    ⟨fun i => (eq _ (by omega)).trans (out.init.target i),
      (restore.frame 221 (by decide)).trans out.init.limit⟩,
    fun i => (eq _ (by omega)).trans (out.output i), out.fits,
    (restore.frame 220 (by decide)).trans out.score,
    by rw [restore.frame 222 (by decide)]; exact out.accepted⟩

theorem finish_space (lay : FinishLayout W d v p q r m n) :
    (finishWrites q r m n).card ≤ m+n+21 := by
  let extra : Finset ℕ := {200,210,212,213,226,227}
  have eq : finishWrites q r m n = extra ∪ writes q r m n := by
    ext i
    simp only [finishWrites, afterWrites, MatVec.mem_writes, extra, switchWrites, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, mem_writes]
    omega
  rw [eq]
  apply (Finset.card_union_le ..).trans
  rw [show extra.card = 6 by decide, space lay.clip]
  omega

theorem FinishLayout.preserved (lay : FinishLayout W d v p q r m n)
    (fr : SameOutside (finishWrites q r m n) s y) :
    (∀ i ∈ rg p (m*n), y i = s i) ∧ (∀ i ∈ rg d (n*n), y i = s i) ∧
    (∀ i ∈ rg v n, y i = s i) := by
  have safe (i : ℕ) (hi : 256 < i) (hq : i ∉ rg q m) (hr : i ∉ rg r n) : y i = s i := by
    rw [mem_rg] at hq hr
    apply fr
    simp only [finishWrites, afterWrites, MatVec.mem_writes, switchWrites, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, mem_writes]
    omega
  refine ⟨fun i h => safe i ?_ (Finset.disjoint_left.mp lay.clip.xq h)
    (Finset.disjoint_left.mp lay.clip.xr h), fun i h => safe i ?_ (Finset.disjoint_left.mp lay.change h)
    (Finset.disjoint_left.mp lay.decoder.matrixFree h), fun i h => safe i ?_
    (Finset.disjoint_left.mp lay.reply h) (Finset.disjoint_left.mp lay.decoder.vectorFree h)⟩
  · have := lay.clip.xHigh
    rw [mem_rg] at h
    omega
  · exact lay.decoder.matrixHigh.trans_le (mem_rg.mp h).1
  · exact lay.decoder.vectorHigh.trans_le (mem_rg.mp h).1

#print axioms after_exact
#print axioms restore_exact
#print axioms finish_space
#print axioms FinishLayout.preserved

end CVPRelease.ClipRAM
