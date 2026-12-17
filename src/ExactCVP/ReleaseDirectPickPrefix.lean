import ExactCVP.ReleaseDirectPickBank

/-! # Strengthened frames for the fuel and correction calls

These are refinements of ListFuel.prefix_run and CorrectionLoop.execute.
We retain the low-register and gap equalities from their physical component
runs, with exactly the upstream prices and placements.
-/

namespace CVPRelease.DirectPick

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_length fragment_seq)
open RSA.Machine.Primitives (coinFree)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Edge (Fits TableAt RowAt ExactRun)
open ScoreRAM (clearedX clearedV)

open CorrSpace (Plan Entry)
open ScheduleRAM (budget)
open FlagImage (Local)

section Fuel
open ListFuel (Start actual cost Extras install ops)
open DenomRAM (addrLen)
open CVPBase.Distance (denominator)

variable {m n p a d x y : ℕ} {H : Program} {A : Basis m n} {t : Fin m → ℚ}
  {us raw : List (Coeff n)} {b q : ℤ} {s z : State} {plan : Plan}

theorem fuel_prefix (h : Start plan A t us raw p a d x y b q s)
    (site : Guest.Placed H s.pc (ListFuel.program s.pc)) :
    ∃ v, Local H s v (cost A t p a d x y b q s.pc) ∧ v.pc = s.pc+107 ∧
      ListReturn.Start (actual plan A d x y) A t us raw a d ((x:ℚ)/y) b q v ∧
      Guest.Placed H v.pc (ListReturn.program v.pc) ∧ Bank s.mem v.mem ∧
      (∀ i, 257 ≤ i → v.mem i = s.mem i) := by
  unfold ListFuel.program at site
  obtain ⟨z,k,r⟩ := CorrFuel.placed_run h.high h.grid h.fields h.valid.2 rfl h.live
    (Compile.placed_left site)
  have top := Compile.placed_right site
  rw [CorrFuel.code_length,← r.pc] at top
  have pre := r.paid.frame
  have keep (i : ℕ) (lo : 136 ≤ i) (hi : i ≤ 139) : z.mem i = s.mem i :=
    pre i (by rw [CorrFuel.mem_writes]; omega)
  have ext : Extras a (denominator A t) b q z.mem :=
    ⟨(keep _ le_rfl (by decide)).trans h.extras.cap,
     (keep _ (by decide) (by decide)).trans h.extras.multiplier,
     (keep _ (by decide) (by decide)).trans h.extras.numerator,
     (keep _ (by decide) le_rfl).trans h.extras.denominator⟩
  obtain ⟨v,ret,ha,he,hb,hq⟩ := install ext r.paid.live (Compile.placed_left top)
  have first : run H k s = PMF.pure z := (r.paid.spans _ le_rfl).run
  have reach : z ∈ (run H k s).support := by rw [first];simp
  have one : Local H s z (CorrFuel.timeBudget m n (CorrFuel.inputLength A) d.size
      (x.size+y.size) (addrLen p) (addrLen s.pc)) :=
    ⟨⟨k,Nat.le_of_add_le_add_left ((PublicCopy.live_ticks reach r.paid.live).trans r.time),first⟩,
      r.time,r.paid.live⟩
  have two : Local H z v (budget 5 (ListFuel.width a (denominator A t) b q)).time :=
    ⟨⟨_,Nat.le_mul_of_pos_left _ (by omega),ret.run_eq⟩,ret.paid,ret.live⟩
  have pc : v.pc = s.pc+107 := by rw [ret.next,r.pc]
  have last := Compile.placed_right top
  rw [show (ScheduleRAM.code (block ops) z.pc).length = 5 from rfl,← ret.next,← pc] at last
  have stable (i : ℕ) (ok : 120 ≤ i ∧ i ≤ 129 ∧ i ≠ 126 ∨ i = 131 ∨ 140 ≤ i ∧ i ≤ 199 ∨ 257 ≤ i) :
      v.mem i = s.mem i :=
    (ret.frame i (by simp [ListFuel.writes]; omega)).trans (pre i (by rw [CorrFuel.mem_writes]; omega))
  have hi (i : ℕ) (low : 257 ≤ i) := stable i (by omega)
  obtain ⟨mx,ty,ms,num,root,count,free⟩ := h.pointers
  have r₀ := h.bounds.matrix
  have r₁ := h.bounds.target
  have r₂ := h.bounds.moves
  have r₃ := h.bounds.roots
  have r₄ := h.bounds.high
  refine ⟨v,one.join two,pc,⟨⟨⟨(stable 120 (by decide)).trans h.grid.rows,
    (stable 121 (by decide)).trans h.grid.cols,(stable 122 (by decide)).trans mx,
    (stable 123 (by decide)).trans ty,(stable 124 (by decide)).trans ms,
    (stable 125 (by decide)).trans num,(ret.frame 126 (by decide)).trans r.result.cap,
    (stable 127 (by decide)).trans root,(stable 128 (by decide)).trans count,
    (stable 129 (by decide)).trans free⟩,?_,?_,?_,?_,?_⟩,h.matrixHigh,h.targetHigh,rfl,
    ha,(stable 131 (by decide)).trans h.grid.depth,he,hb,hq,h.positive,?_,ret.live⟩,last,
    fun i hi => stable i (by unfold Saved at hi; omega),hi⟩
  · exact ⟨r₀,r₁,r₂,r₃,h.bounds.matrixEnd,h.bounds.targetEnd,h.bounds.movesEnd,h.bounds.rootsEnd⟩
  · intro i j;exact (hi _ (by unfold actual; dsimp; omega)).trans (h.matrix i j)
  · intro i;exact (hi _ (by unfold actual; dsimp; omega)).trans (h.target i)
  · intro i a eq j;exact (hi _ (by unfold actual; dsimp; omega)).trans (h.moves i a eq j)
  · intro i a eq j;exact (hi _ (by unfold actual; dsimp; omega)).trans (h.rows i a eq j)
  · intro i hi';exact (hi _ (by change plan.free ≤ i at hi'; omega)).trans (h.tail i hi')


end Fuel

section Pass
open CorrectionLoop (backup save)
variable {m n : ℕ} {s : State} {H : Program} {B : Basis m n} {t : Fin m → ℚ}
  {us xs : List (Coeff n)} {p : Plan}

theorem correction (h : Entry p B t us xs s.mem) (clean : Guest.Clean p.free s.mem)
    (live : s.halted = false) (site : Guest.Placed H s.pc (CorrectionLoop.program s.pc)) :
    let ys := CleanList.survivors B t us xs p.cap
    let f := p.stop m n us.length xs.length
    ∃ z, Local H s z (CorrectionLoop.price p B t us xs s.pc) ∧ z.pc = s.pc+302 ∧
      z.mem 135 = (f:ℤ) ∧ z.mem 102 = (p.free:ℤ) ∧ z.mem 107 = (ys.length:ℤ) ∧
      CorrBatch.Rows z.mem p.free ys ∧ Guest.Clean f z.mem ∧
      (∀ i, 257 ≤ i → i < p.free → z.mem i = s.mem i) ∧
      (∀ i, 120 ≤ i → i ≤ 255 → i ≠ 135 → z.mem i = s.mem i) := by
  intro ys f
  unfold CorrectionLoop.program at site
  obtain ⟨v,r⟩ := CorrSpace.space_placed h live (Compile.placed_left site)
  have loc : v.pc = s.pc+66 := r.pc
  have more := Compile.placed_right site
  rw [CorrSpace.length,← loc] at more
  obtain ⟨w,hold,ptr⟩ := backup r.output.extra.next r.live (Compile.placed_left more)
  have last := Compile.placed_right more
  have eq : w.pc = s.pc+68 := by rw [hold.next,loc]
  rw [show (ScheduleRAM.code (block save) v.pc).length = 2 from rfl,← hold.next,← eq] at last
  let cfg := p.config m n us.length xs.length
  have low := h.bounds.high
  have order := p.order m n us.length xs.length
  have upper (i : ℕ) (lo : 257 ≤ i) : w.mem i = v.mem i := hold.frame _ (by simp; omega)
  have initial := r.output.raw
  have arr := initial.space.bounds
  have pass : CorrPass.Entry cfg B t us xs p.roots p.free w.mem := by
    refine ⟨⟨?_,initial.space,?_,?_,?_⟩,⟨?_,?_,?_⟩,r.output.buffers,?_⟩
    · have regs := initial.ports
      constructor <;> rw [hold.frame _ (by decide)]
      all_goals first | exact regs.rows | exact regs.cols | exact regs.base | exact regs.matrix | exact regs.target | exact regs.moves | exact regs.number | exact regs.budget
    · intro i j;exact (upper _ (by unfold cfg CorrSpace.Plan.config; dsimp; omega)).trans (initial.matrix i j)
    · intro i;exact (upper _ (by unfold cfg CorrSpace.Plan.config; dsimp; omega)).trans (initial.target i)
    · intro i x hi j
      exact (upper _ (by unfold cfg CorrSpace.Plan.config; dsimp; omega)).trans (initial.moves i x hi j)
    · exact (hold.frame _ (by decide)).trans r.output.extra.input
    · exact (hold.frame _ (by decide)).trans r.output.extra.count
    · exact (hold.frame _ (by decide)).trans r.output.extra.output
    · intro i x hi j
      have := h.bounds.roots
      exact (upper _ (by omega)).trans (r.output.rows i x hi j)
  obtain ⟨y,u,z,k,call⟩ := CorrPass.run_pass last hold.live pass
  have kept := call.retained le_rfl call.supported
  have hv : v ∈ (run H (CorrSpace.ticks m n us.length) s).support := by rw [r.law]; simp
  have first : Local H s v (CorrSpace.wireBudget p B t us xs.length s.pc) :=
    ⟨⟨_,Nat.le_of_add_le_add_left ((PublicCopy.live_ticks hv r.live).trans (CorrSpace.wire_time r)),
      r.law⟩,CorrSpace.wire_time r,r.live⟩
  have second : Local H v w (budget 2 f.size).time :=
    ⟨⟨_,Nat.le_mul_of_pos_left _ (by omega),hold.run_eq⟩,hold.paid,hold.live⟩
  have act : Local H w z (CorrPass.budget cfg B t us xs w.pc) :=
    ⟨⟨_,Nat.le_of_add_le_add_left ((PublicCopy.live_ticks call.supported call.live).trans call.paid),
      call.law⟩,call.paid,call.live⟩
  rw [hold.next,loc] at act
  refine ⟨z,(first.join second).join act,by rw [call.pc,hold.next,loc],
    (kept.bank _ (by decide) (by decide)).trans ptr,?_,call.dense.1,call.dense.2.2.1,?_,?_,?_⟩
  · exact (call.batch.fixed le_rfl call.batch.supported).2.1.output
  · have endAt : cfg.moveBase ≤ f := Nat.le_add_right ..
    apply call.clean_tail endAt _ le_rfl call.supported
    intro j hj
    exact (upper _ (by unfold f at hj; omega)).trans (CorrSpace.clean_tail r clean j hj)
  · intro j hj hi
    exact (kept.gap _ (by omega) (hi.trans_le order.1) (.inl hi)).trans
      ((upper _ (by omega)).trans ((h.bounds.protected r.frame).prior _ (by omega) hi))
  · intro j lo hi ne
    exact (kept.bank _ (by omega) (by omega)).trans ((hold.frame j (by simp; omega)).trans
      (r.frame j (by rw [CorrSpace.mem_writes]; omega)))


end Pass

#print axioms fuel_prefix
#print axioms correction

end CVPRelease.DirectPick
