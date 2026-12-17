import ExactCVP.ReleaseSpineBudgetSupport

/-!
# The recursive forest inventory on the very same tape

Use the finite replay once. The polymorphic spine equality identifies
the whole final supplier state, so the measurements of the local typed
recursion have exactly the length log computed by the reversed zip.
-/

namespace CVPRelease.SpineBudget

open Spine (Frame)
open SpineLaw (joint confidence History top rank)
open RecPlan (fair)
open ForestCost (Call Slot capture total widthBudget)
open InputBounds (W)
open CVP.Parameters (HasRate constant_one)
open LinkRate (length_rate rank_rate mul_zero_rate)

variable {p n d a L : ℕ} {A : Spec.Basis p n} {t : Fin p → ℚ} {q margin : ℚ}
    {back : List (Frame n)} {h : History}

/-- Upper bound for the scalar scan used by the independent inventory. -/
def forestWidth (n L : ℕ) := 2 * (1 + W L + Nat.pow (L+n+W L+2) 4) +
  (n+1) * (levelLimit n + 4*(2*n) + 4)

theorem forestWidth_rate : HasRate forestWidth 0 :=
  (LinkRate.scale_rate 2 ((constant_one.add InputBounds.W_rate).add
    (SvcRate.pow_rate (((length_rate.add rank_rate).add InputBounds.W_rate).add
      (LinkRate.const_rate 2)) 4))).add
    (mul_zero_rate (rank_rate.add constant_one)
      ((levelLimit_rate.add (LinkRate.scale_rate 4 (LinkRate.scale_rate 2 rank_rate))).add
        (LinkRate.const_rate 4)))

theorem Original.width_le (cert : Original A t q margin d a L back) :
    let C : Call p := ⟨n,A,t,q⟩
    widthBudget n (rank A q) C.inputBits ≤ forestWidth n L := by
  intro C
  have hw := C.inputBits_le cert.input.independent cert.input.basis cert.input.scale.fits
  have hp := cert.dimension
  have hlog := logarithm_le n
  have height : Regime.height n ≤ levelLimit n :=
    (Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left hlog 4)).trans (Nat.le_succ _)
  have hr : rank A q ≤ n := Nat.sub_le ..
  change C.inputBits ≤ 1 + W L + (p+n+W L+2)^4 at hw
  rw [widthBudget,forestWidth,Nat.pow_eq]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (hw.trans (by gcongr)))
    (Nat.mul_le_mul (Nat.succ_le_succ hr) (by omega))

/-- The table and all the slots are from a single deterministic run of
the independent observer, including on histories of empty tables. -/
theorem Payment.report (payable : Payment A t q d a back)
    (mem : h ∈ (joint fair A t (confidence n) back).support) :
    let C : Call p := ⟨n,A,t,q⟩
    let H := widthBudget n (rank A q) C.inputBits
    let b := confidence n
    ∃ tape : List Bool, tape.length = auxBits A t back h ∧
      joint capture A t b back (tape,[]) = (h,[],blocks A t back h) ∧
      let obs := ForestCost.observe capture n b (n+1) C (tape,[])
      let ss := obs.1.2
      obs.1.1 = SpineLaw.read (rank A q) (top h) ∧
      obs.2 = ([],blocks A t back h) ∧
      ForestCost.Report C n b H obs.1.1 ss ∧
      ss.map Slot.fresh = blocks A t back h ∧ ss.length = (SpineLaw.edges back).length ∧
      total Slot.fresh ss = auxBits A t back h ∧
      total Slot.records ss ≤ recordLimit n d ∧ total Slot.captured ss ≤ rowLimit n d ∧
      ∀ P : ForestCost.Prices,
        P.work n ss ≤ (residual n d+1)*P.call + recordLimit n d * P.unit n b H := by
  intro C H b
  have hm := mem
  rw [← List.reverse_reverse back] at hm
  have replay := joint_replay payable.law.trace hm
  rw [List.reverse_reverse] at replay
  obtain ⟨tape,len,run⟩ := replay
  have exactRun := run [] []
  rw [List.append_nil,List.append_nil] at exactRun
  refine ⟨tape,len,exactRun,?_⟩
  intro obs ss
  have same := SpineLaw.plan_top capture A t payable.positive b
  rw [← payable.law.records] at same
  have eq := congrFun same (tape,[])
  let typed := RecPlan.build capture n b A t q (tape,[])
  change (top (joint capture A t b back (tape,[])).1,
    (joint capture A t b back (tape,[])).2) = (SpineLaw.erase typed.1,typed.2) at eq
  rw [exactRun] at eq
  obtain ⟨erase,report,state,_⟩ := ForestCost.capture_build C n b le_rfl payable.positive tape []
  change (obs.1.1,obs.2) = typed at erase
  have returned : (top h,([] : List Bool),blocks A t back h) =
      (SpineLaw.erase obs.1.1,obs.2) := by rw [← erase] at eq; exact eq
  have final := (congrArg Prod.snd returned).symm
  have logs : ss.map Slot.fresh = blocks A t back h := by
    change obs.2 = (_, ss.map Slot.fresh ++ []) at state
    rw [List.append_nil] at state
    exact congrArg Prod.snd (state.symm.trans final)
  have saved : C.out n ≤ residual n d := payable.saved
  obtain ⟨_,_,_,_,cap,_,records,_⟩ := report.at_rank saved
  refine ⟨?_,final,report,logs,?_,?_,records,cap,?_⟩
  · have readback := congrArg (SpineLaw.read (rank A q)) (congrArg Prod.fst returned)
    exact (SpineLaw.read_erase obs.1.1).symm.trans readback.symm
  · have lengths := congrArg List.length logs
    rw [List.length_map,blocks,List.length_map,List.length_zip,List.length_reverse,
      List.length_tail,(payable.law.shape mem).1,SpineLaw.edges_length,min_self] at lengths
    exact lengths.trans (SpineLaw.edges_length back).symm
  · rw [ForestCost.total_eq,logs,auxBits,ForestCost.total_eq]
    rfl
  · intro P
    exact (P.work_le report.inventory).trans
      (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ saved))
        (Nat.mul_le_mul_right _ (ForestCost.recordBudget_mono _ _ saved)))

end CVPRelease.SpineBudget
