import ExactCVP.ReleaseOtherRowsTransfer

/-!
# Optional consecutive placement after LabelMaterial

Only the initial 146 instructions use the older scratch convention. The
standalone 76-instruction suffix preserves 240 through 255 throughout.
The two loops have independent counts r and v.
-/

namespace CVPRelease.OtherRows

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)

open LabelMaterial (Pairs)
open RSA.Machine.Primitives (coinFree)

variable {W : Window} {b : Bases} {s z : Memory} {v m n w : ℕ}
  {C : Twice.Cleared m n} {Y : IntTable v n} {h : Fin n → ℤ}

variable {p : LabelMaterial.Bases} {u r : ℕ} {A : IntTable u n} {ids : Pairs r u}
  {P : Program} {t y : State} {H L : ℕ}

/-- All the previous results survive even while the other rows are being written. -/
theorem Execution.retains (ex : Execution W L P t y b C Y h)
    (l : LabelMaterial.Layout W p u r m n) (next : Layout W b v m n)
    (sep : Retain p b u r v m n) (old : LabelMaterial.Result p C A h ids t.mem) :
    LabelMaterial.Result p C A h ids y.mem ∧
      ∀ k ≤ ticks v m n, ∀ z ∈ (run P k t).support, LabelMaterial.Result p C A h ids z.mem := by
  have args := (ex.inputs 0 (Nat.zero_le _) t ((PMF.mem_support_pure_iff _ _).mpr rfl)).args
  exact ⟨keep_material l next sep args old ex.outside,
    fun k hk z hz => keep_material l next sep args old (ex.frame k hk z hz)⟩

def pipelineText : Text := .seq LabelMaterial.materialText rowsText
def pipelineProgram (pc : ℕ) : Program := fragment ctl (lowered pipelineText) pc
def pipelineTicks (r v m n : ℕ) := LabelMaterial.ticks r m n + ticks v m n
def pipelineWrites (p : LabelMaterial.Bases) (b : Bases) (r v m n : ℕ) :=
  LabelMaterial.writes p r m n ∪ writes b v m n

theorem pipeline_clean : coinFree (lowered pipelineText) = true := rfl
theorem pipeline_size : (lowered pipelineText).size = 222 := rfl

theorem pipeline_rate (r v m n : ℕ) : pipelineTicks r v m n =
    17 + r*(m*(20*n+42)+21*n+61) + v*(25+12*n+m*(10*n+27)) := by
  rw [pipelineTicks, (LabelMaterial.rate ..).1, rate]
  omega

theorem pipeline_exact (l : JointLayout W p b u r v m n)
    (prior : LabelMaterial.Entry p C A h ids s) (d : Entry b C Y h s)
    (pa : LabelMaterial.Bounds w C A h) (a : Bounds w C Y h)
    (wide : LabelMaterial.width u n w ≤ W.width) :
    ∃ z, ExactRun W pipelineText s z (pipelineTicks r v m n) (pipelineWrites p b r v m n) ∧
      LabelMaterial.Result p C A h ids z ∧ Result b C Y h z := by
  obtain ⟨mid, first, old⟩ := LabelMaterial.material_exact l.old prior pa wide
  have e := d.after_material l old first.frame
  have ww : 3*(w+2) ≤ W.width := (le_max_right ..).trans wide
  obtain ⟨z, last, res, _⟩ := rows_exact l.next e a ww
  exact ⟨z, (first.enlarge Finset.subset_union_left).seq (last.enlarge Finset.subset_union_right),
    keep_material l.old l.next l.retain e.args old last.frame, res⟩

theorem pipeline_run (l : JointLayout W p b u r v m n)
    (prior : LabelMaterial.Entry p C A h ids s) (d : Entry b C Y h s)
    (pa : LabelMaterial.Bounds w C A h) (a : Bounds w C Y h)
    (wide : LabelMaterial.width u n w ≤ W.width) :
    Runs W pipelineText s (pipelineTicks r v m n) (pipelineWrites p b r v m n) (fun z =>
      LabelMaterial.Result p C A h ids z ∧ Result b C Y h z ∧
      SameOutside (pipelineWrites p b r v m n) s z) ∧
    PrefixIn pipelineText s (pipelineTicks r v m n) (pipelineWrites p b r v m n) := by
  obtain ⟨_, path, old, res⟩ := pipeline_exact l prior d pa a wide
  exact ⟨path.runs ⟨old, res, path.frame⟩, path.writes⟩

/-- The cut state is the actual return state of the first fragment and
the entry state of the second. No caller instructions intervene. -/
theorem pipeline_placed (l : JointLayout (LabelMaterial.window H u n w) p b u r v m n)
    (prior : LabelMaterial.Entry p C A h ids t.mem) (d : Entry b C Y h t.mem)
    (pa : LabelMaterial.Bounds w C A h) (a : Bounds w C Y h)
    (live : t.halted = false) (code : At P t.pc (pipelineProgram t.pc)) (limit : t.pc+222 ≤ L) :
    ∃ cut z, LabelMaterial.Returned (LabelMaterial.window H u n w) L P t cut 146
        (LabelMaterial.ticks r m n) (LabelMaterial.writes p r m n) ∧
      Entry b C Y h cut.mem ∧ Execution (LabelMaterial.window H u n w) L P cut z b C Y h ∧
      LabelMaterial.Returned (LabelMaterial.window H u n w) L P t z 222
        (pipelineTicks r v m n) (pipelineWrites p b r v m n) ∧
      LabelMaterial.Result p C A h ids z.mem ∧ Result b C Y h z.mem ∧
      z.time ≤ t.time + (LabelMaterial.window H u n w).unit L *
        (17 + r*(m*(20*n+42)+21*n+61) + v*(25+12*n+m*(10*n+27))) ∧
      ∀ k ≤ ticks v m n, ∀ x ∈ (run P k cut).support, LabelMaterial.Result p C A h ids x.mem := by
  obtain ⟨cut, first, old, _⟩ := LabelMaterial.material_placed l.old prior pa le_rfl live
    (P := P) code.first (L := L) (by omega)
  have frame := first.frame _ le_rfl cut (by rw [first.result, PMF.mem_support_pure_iff])
  have e := d.after_material l old frame
  have placed : At P cut.pc (rowsProgram cut.pc) := by
    rw [first.pc]
    exact code.second
  obtain ⟨z, last⟩ := rows_placed l.next e a (le_max_right ..) first.live placed
    (L := L) (by rw [first.pc]; omega)
  obtain ⟨kept, pre⟩ := last.retains l.old l.next l.retain old
  obtain ⟨_, path, _, _⟩ := pipeline_exact l prior d pa a le_rfl
  obtain ⟨f, full, _⟩ := LabelMaterial.placed (post := fun _ => True) path trivial live code limit
  have eq : f = z := by
    have whole := full.result
    rw [pipelineTicks, LinftySVP.Algorithm.run_add, first.result, PMF.pure_bind, last.result] at whole
    have mem : f ∈ (PMF.pure z).support := by rw [whole, PMF.mem_support_pure_iff]
    exact (PMF.mem_support_pure_iff _ _).mp mem
  subst f
  exact ⟨cut, z, first, e, last, full, kept, last.output, by rw [← pipeline_rate]; exact full.time, pre⟩

#print axioms pipelineText
#print axioms pipelineProgram
#print axioms pipeline_run
#print axioms pipeline_placed
#print axioms Execution.retains

end CVPRelease.OtherRows
