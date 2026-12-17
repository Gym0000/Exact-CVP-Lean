import ExactCVP.ReleaseCutGramTransfers

/-! # Transfer bounds for the copy, the diagonal and the suffix batch -/

namespace CVPRelease.CutGram

open LinftySVP.Algorithm (Memory bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open GramCore (Column Data)
open GramRAM
open Edge (Fits FitsTable)
open Chunks (blockLog indirect)
open LinftySVP.Algorithm.Structured.Op renaming eval → opEval, instruction → opInstruction

variable {W : Window} {s : Memory} {p q r m n w k : ℕ} {A : Data m n} {t : Column m}
  {v x y : Column m} {X Y : Data m n} {d e : ℤ}

theorem copy_transfer (lay : GramLayout W p q m n) (hx : Small w A t)
    (width : w ≤ (W.env 0).width) (hk : k < (n+1)*m)
    (h : CopyInv p q A t (k+1) s) :
    Transfers (W.env 0).width (block copyOps) s 5 := by
  have high := lay.qLow
  have word := (h.input.xs.flat_bits hx hk).trans width
  refine ⟨[none, none, some (.read (q+k) (s (q+k))), none, some (.write (p+k) (s (q+k)))],
    rfl, ?_, by simp [FitsAccess, word]⟩
  apply Edge.Observed.ops _ (by simp [copyOps, Named.Op.lower])
  have eq : ((q : ℤ)+k).toNat = q+k := by omega
  have ep : ((p : ℤ)+k).toNat = p+k := by omega
  simp [copyOps, blockLog, Named.Op.lower, opInstruction, opEval, indirect, Finsupp.update_apply,
    h.input.original, h.input.pivot, h.one, h.count, eq, ep, show q+k ≠ 26 by omega,
    show q+k ≠ 27 by omega]

theorem copy_transfers (lay : GramLayout W p q m n) (input : FullInput p q A t s)
    (hx : Small w A t) (width : w ≤ (W.env 0).width) :
    Transfers (W.env 0).width copyText s (copyTicks m n) := by
  obtain ⟨a, init, one, count⟩ := copyInit_exact lay input.dim input.count
  have start : CopyInv p q A t ((n+1)*m) a :=
    ⟨input.keep lay (init.frame.mono Finset.subset_union_left), one, count,
      fun _ hj hjk => False.elim (Nat.not_le_of_gt hj hjk)⟩
  have first : Transfers (W.env 0).width (block copyInit) s 3 :=
    Transfers.direct _ (by simp [copyInit, Named.Op.lower]) rfl
  exact first.seq init (Transfers.countdown (r := 26) (b := block copyOps) (k := 5)
    (I := CopyInv p q A t) (fun _ _ h => h.count) (fun _ _ h => h.control lay)
    (fun _ _ hk h => h.round lay hx width hk)
    (fun _ _ hk h => copy_transfer lay hx width hk h) start)

theorem diagonal_transfers (lay : DotLayout W p q m) (input : DotInput p q v x s)
    (hv : Fits w v) (hx : Fits w x) (width : 2*w ≤ W.width) :
    Transfers (W.env 0).width diagonalText s (diagonalTicks m) := by
  have wd := dot_fits lay.dim width
  have le := (word_le_dot w m).trans wd
  obtain ⟨a, path, _⟩ := dot_exact lay input hv hx wd
  have first : Transfers (W.env 0).width dotText s (dotTicks m) := by
    refine ⟨_, dotLog_length .., dot_accesses lay input hv hx width, ?_⟩
    rw [dotLog, List.forall_mem_append]
    refine ⟨by simp [FitsAccess], Edge.loopLog_all trivial ?_ _ _⟩
    intro i
    simp [dotRoundLog, readLog, FitsAccess, (hv i).trans le, (hx i).trans le]
  exact first.seq path (Transfers.direct handoffOps (by simp [handoffOps, Named.Op.lower]) rfl)

theorem project_transfers (lay : Layout W p q r m) (input : GramRAM.Input p q r d e v x y s)
    (hd : bits d ≤ w) (he : bits e ≤ dotWidth w m)
    (hv : Fits w v) (hx : Fits w x) (hy : Fits w y) (width : 3*w ≤ W.width) :
    Transfers (W.env 0).width projectText s (projectTicks m) := by
  refine ⟨_, projectLog_length .., project_accesses lay input hd he hv hx hy width, ?_⟩
  intro a ha
  have ok := log_allowed lay input he hv hx hy a ha
  have le := project_fits lay.toDotLayout.dim width
  match a with
  | none => trivial
  | some (.read _ _) =>
    exact ok.2.2.2.2.trans ((word_le_dot w m).trans ((dot_le_project w m).trans le))
  | some (.write _ _) => exact ok.2.2.2.2.1.trans le

theorem batch_transfer (lay : BatchLayout W p q r m n)
    (hd : bits d ≤ w) (he : bits e ≤ dotWidth w m)
    (hv : Fits w v) (hx : FitsTable w X) (hy : FitsTable w Y)
    (width : 3*w ≤ W.width) (hk : k < n) (h : BatchInv p q r d e v X Y (k+1) s) :
    Transfers (W.env 0).width batchBody s (3+projectTicks m) := by
  let i : Fin n := ⟨k, hk⟩
  obtain ⟨a, pre, cur⟩ := back_exact lay h.data.dim h.cursor hk
  have data := h.data.keep lay (pre.frame.mono Finset.subset_union_left)
  have old : Edge.RowAt a (r+i.val*m) (Y i) := by simpa [partialTable, i] using data.ys i
  have input : GramRAM.Input p (q+i.val*m) (r+i.val*m) d e v (X i) (Y i) a :=
    ⟨⟨data.dim, data.pivot, cur.original, data.vs, data.xs i⟩, cur.residual,
      data.denom, data.scale, old⟩
  have first : Transfers (W.env 0).width (block backOps) s 3 :=
    Transfers.direct _ (by simp [backOps, Named.Op.lower]) rfl
  exact first.seq pre (project_transfers (lay.col i) input hd he hv (hx i) (hy i) width)

theorem batch_transfers (lay : BatchLayout W p q r m n)
    (input : BatchInput p q r d e v X Y s) (hd : bits d ≤ w) (he : bits e ≤ dotWidth w m)
    (hv : Fits w v) (hx : FitsTable w X) (hy : FitsTable w Y) (width : 3*w ≤ W.width) :
    Transfers (W.env 0).width batchText s (batchTicks m n) := by
  obtain ⟨a, init, cur⟩ := seek_exact lay input.dim input.original input.residual input.count
  have start : BatchInv p q r d e v X Y n a := by
    refine ⟨?_, cur⟩
    rw [partial_start]
    exact input.toResident.keep lay (init.frame.mono Finset.subset_union_left)
  have first : Transfers (W.env 0).width (block seekOps) s 5 :=
    Transfers.direct _ (by simp [seekOps, Named.Op.lower]) rfl
  exact first.seq init (Transfers.countdown (r := 26) (b := batchBody) (k := 3+projectTicks m)
    (I := BatchInv p q r d e v X Y) (fun _ _ h => h.cursor.count) (fun _ _ h => h.control lay)
    (fun _ _ hk h => h.round lay hd he hv hx hy (project_fits lay.dim width) hk)
    (fun _ _ hk h => batch_transfer lay hd he hv hx hy width hk h) start)

/-- The diagonal and each suffix visit use the actual live table bound. -/
theorem body_transfers (lay : GramLayout W p q m n) (wide : AtCuts W A t)
    (i : Fin n) (input : Snapshot p q A t (GramCore.run A t i.val) i.val s) :
    Transfers (W.env 0).width body s (stageTicks m (n-i.val)+1) := by
  obtain ⟨w, hx, hy, width⟩ := wide i
  let T := GramCore.run A t i.val
  have entry : DotInput (p+i.val*m) (q+i.val*m) (T.cols i) (A i) s :=
    ⟨input.dim, input.pivot, input.original, input.ys.col i, input.xs.col i⟩
  have diag := diagonal_transfers (lay.diagonal i) entry (hy.2.1 i) (hx.1 i) (by omega)
  obtain ⟨a, b, first, second, ready⟩ := prepare_batch i lay input hx hy width
  have he := dot_bits (hy.2.1 i) (hx.1 i)
  have batch := batch_transfers (lay.batch i) ready hy.1 he
    (hy.2.1 i) (hx.rest i) (hy.2.rest i) width
  obtain ⟨c, call, _⟩ := batch_exact (lay.batch i) ready hy.1 he
    (hy.2.1 i) (hx.rest i) (hy.2.rest i) width
  have adv : Transfers (W.env 0).width (block advanceOps) a 2 :=
    Transfers.direct _ (by simp [advanceOps, Named.Op.lower]) rfl
  have fin : Transfers (W.env 0).width (block finishOps) c 4 :=
    Transfers.direct _ (by simp [finishOps, Named.Op.lower]) rfl
  have stage := diag.seq first (adv.seq second (batch.seq call fin))
  obtain ⟨_, path, _⟩ := stage_exact i lay input hx hy width
  exact stage.seq path (Transfers.direct decrement (by simp [decrement, Named.Op.lower]) rfl)

theorem loop_transfers (lay : GramLayout W p q m n) (wide : AtCuts W A t)
    (hk : k ≤ n) (l i : ℕ) (total : i+l = k)
    (input : Snapshot p q A t (GramCore.run A t i) i s) (num : s 217 = (l : ℤ)) :
    Transfers (W.env 0).width loopText s (loopTicks m (n-k) l) := by
  induction l generalizing s i with
  | zero => exact Transfers.done (r := 217) (by change ¬0 < s 217; omega)
  | succ l ih =>
    let j : Fin n := ⟨i, by omega⟩
    have on : 0 < s 217 := by omega
    obtain ⟨a, step, next, left⟩ := body_exact lay wide j (total.le.trans hk) input num
    have back : (a.update ctl 1) 217 = (l : ℤ) := by
      simp [show ctl = 256 from rfl, Finsupp.update_apply, left]
    have tail := ih (i+1) (by omega) (next.control lay) back
    rw [loopTicks, show n-k+(l+1) = n-j.val by dsimp [j]; omega]
    exact Transfers.more (r := 217) on step (body_transfers lay wide j input) tail

/-- In particular the indirect word bound is independent of code placement. -/
theorem cut_transfers (lay : GramLayout W p q m n) (input : CutInput p q A t k s)
    (hk : k ≤ n) (ind : LinearIndependent ℚ (GramCore.basis A).col) (small : Small w A t)
    (wide : 3*GramActual.field m n w ≤ W.width) :
    Transfers (W.env 0).width cutText s (ticks m n k) := by
  obtain ⟨a, init, start, num⟩ := init_exact lay input small (input_width wide)
  exact (copy_transfers lay input.toFullInput small (input_width wide)).seq init
    (loop_transfers lay (GramActual.stages ind small wide) hk k 0 (Nat.zero_add _) start num)

#print axioms copy_transfers
#print axioms diagonal_transfers
#print axioms project_transfers
#print axioms batch_transfers
#print axioms body_transfers
#print axioms loop_transfers
#print axioms cut_transfers
end CVPRelease.CutGram
