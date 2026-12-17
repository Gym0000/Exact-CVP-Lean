import ExactCVP.ReleaseAuxLedgerCharge

/-!
# Specialization to an actual ascent

A request carries a table supported by the law for the remaining suffix.
Transport it into the joint history of the original plan to recover the
length bound. The rank bound uses the preceding frame, even when the
initial cut is zero.
-/
namespace CVPRelease.AuxLedger

open LinftySVP.Algorithm (Program State bits)
open RiseLoop (Input Request free base)
open AuxRequest (Original job facts)
open SpineBudget (rowLimit residual)
open SpineLaw (Table confidence)
open GramCore (Data Column)
open RecPlan (fair)

variable {m n d i unit grow b U : ℕ} {x : Input m n} {P : Program} {entry s : State}
    {X : Data m n} {y : Column m} {xs : Table} {hi : i+1 < x.frames.length}

/-- The live table belongs to the original history, including its order,
the rank of every row and the terminal singleton at stride zero. -/
theorem supported (start : RiseLoop.Start x entry) (req : Request x P entry unit i hi xs s) :
    SpineBudget.Child x.A x.t (confidence n) x.frames[i+1] xs := by
  have law : SpineLaw.Agreement x.A x.t x.variance (confidence n) x.frames.reverse :=
    SpineLaw.agreement _ _ start.variance _
  have split : x.frames.reverse.reverse = x.frames.take (i+1) ++
      x.frames[i+1] :: x.frames.drop (i+2) := by
    rw [List.reverse_reverse,← List.drop_eq_getElem_cons hi,List.take_append_drop]
  have suffix := SpineLaw.joint_drop x.A x.t (confidence n) (x.frames.take (i+1))
    x.frames[i+1] (x.frames.drop (i+2))
  rw [← split,List.reverse_reverse] at suffix
  have mem := req.member
  rw [RiseLoop.Input.dist,List.drop_eq_getElem_cons hi,← SpineLaw.top_joint] at mem
  obtain ⟨hist,histMem,rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
  rw [← suffix] at histMem
  obtain ⟨whole,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp histMem
  exact SpineBudget.child law split hw

/-- Both caps concern the job reconstructed from this call, with the
original d and a single use of the filter. -/
theorem job_bounds (orig : Original x X y entry)
    (allowed : GridSolve.allowed x.A d x.variance = true)
    (req : Request x P entry unit i hi xs s) :
    let j := job x X y i hi xs s
    j.rows.length ≤ rowLimit n d ∧ j.cur.cols ≤ residual n d := by
  intro j
  have law : SpineLaw.Agreement x.A x.t x.variance (confidence n) x.frames.reverse :=
    SpineLaw.agreement _ _ orig.start.variance _
  have left : j.parent ∈ x.frames.reverse.reverse := by
    rw [List.reverse_reverse]
    exact List.getElem_mem (Nat.lt_of_succ_lt hi)
  have bound : j.cur.cols ≤ residual n d :=
    req.parent.follows.cols.trans_le ((SpineBudget.outgoing law left).trans
      (SpineBudget.filter_cut allowed).2.2)
  have len : j.rows.length = xs.length := j.rows_length.trans (List.length_map _)
  have less : j.cur.remaining ≤ residual n d :=
    req.parent.follows.rank_drop.le.trans (req.parent.follows.cols.symm.trans_le bound)
  exact ⟨len.trans_le ((supported orig.start req).length.trans
    (ForestCost.rows_mono n (confidence n) less)),bound⟩

/-- The five stored pointers and counters are already below the array
frontier or the original rank. Only the signed original denominator and
the separately supplied cache base require additional controls here. -/
theorem saved_le (orig : Original x X y entry) (req : Request x P entry unit i hi xs s)
    (layer : ArrayBounds (job x X y i hi xs s) (s.pc+31) b)
    (den : bits x.D ≤ b) (cache : x.a ≤ x.firstFree) :
    RiseFrame.savedWidth s.mem ≤ b := by
  let j := job x X y i hi xs s
  have hf : (free s.mem).size ≤ b := (Nat.size_le_size
    ((Nat.le_add_right (free s.mem) 9).trans j.extent)).trans layer.shape.frontier
  have first := (Nat.size_le_size req.bank.floor).trans hf
  have lower : x.d ≤ x.firstFree := Nat.le_add_right ..
  have prev : SpineRAM.top x.d (i+1) ≤ x.firstFree :=
    Nat.add_le_add_left (Nat.mul_le_mul_left 6 hi.le) _
  have rank : n ≤ b := layer.shape.original
  have count : i+1 ≤ n := by have := x.length; omega
  have md := req.bank.metadata
  have read := req.current.loaded
  apply RiseFrame.savedWidth_le.mpr
  intro r hr
  have cases : r = 160 ∨ r = 161 ∨ r = 162 ∨ r = 163 ∨ r = 165 ∨ r = 166 ∨
      r = 205 ∨ r = 217 ∨ r = 218 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [md.ambient]; exact (Setup.size_self m).trans layer.shape.ambient
  · rw [md.rank]; exact (Setup.size_self n).trans rank
  · rw [md.columns]
    exact (Nat.size_le_size ((Nat.le_add_right ..).trans orig.layout.stop)).trans first
  · rw [md.denominator]; exact den
  · rw [md.records]; exact (Nat.size_le_size lower).trans first
  · rw [md.cache]; exact (Nat.size_le_size cache).trans first
  · rw [read.rank]; exact (Setup.size_self n).trans rank
  · rw [read.ptr]; exact (Nat.size_le_size prev).trans first
  · rw [read.count]; exact (Setup.size_self _).trans (count.trans rank)

/-- Quantify only over genuine requests, using precisely the induction
bound on the incoming frontier from the physical rise loop. -/
def Calls (orig : Original x X y entry) (P : Program) (unit grow : ℕ)
    (test : ∀ {j : AuxEntry.Job m n}, AuxEntry.Valid j → State → Prop) : Prop :=
  ∀ i (hi : i+1 < x.frames.length) xs s (req : Request x P entry unit i hi xs s)
    (high : 265 ≤ base s.mem), free s.mem ≤ x.firstFree+n*grow →
      test (facts orig req high).1 s

/-- A direct consumer for callers with local row and rank certificates.
Neither a cut predicate nor a global bound on all machine states is needed. -/
theorem budget_of_split (orig : Original x X y entry) (room : fee n d b U ≤ unit)
    (input : Calls orig P unit grow fun {j} ok s =>
      j.rows.length ≤ rowLimit n d ∧ j.cur.cols ≤ residual n d ∧
        Split ok (free s.mem) grow P.length s b U) :
    AuxRequest.Budget orig P unit grow := by
  intro i hi xs s req high limit
  obtain ⟨rows,rank,h⟩ := input i hi xs s req high limit
  exact h.consume rows rank room

/-- Under the actual filter, only component certificates and additive
growth remain per call. The caller chooses any sufficient loop unit. -/
theorem request_budget (orig : Original x X y entry)
    (allowed : GridSolve.allowed x.A d x.variance = true)
    (den : bits x.D ≤ b) (cache : x.a ≤ x.firstFree) (inc : grow.size ≤ b)
    (room : fee n d b U ≤ unit)
    (prices : Calls orig P unit grow fun ok s => Components ok P.length (s.pc+31) b U)
    (space : Calls orig P unit grow fun ok s => AuxSeal.last ok ≤ free s.mem + grow) :
    AuxRequest.Budget orig P unit grow := by
  apply budget_of_split orig room
  intro i hi xs s req high limit
  have h := prices i hi xs s req high limit
  obtain ⟨rows,rank⟩ := job_bounds orig allowed req
  exact ⟨rows,rank,h,rfl,saved_le orig req h.layer den cache,inc,space i hi xs s req high limit⟩

#print axioms supported
#print axioms job_bounds
#print axioms saved_le
#print axioms budget_of_split
#print axioms request_budget

end CVPRelease.AuxLedger
