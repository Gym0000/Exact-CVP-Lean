import ExactCVP.ReleaseFinishRateBatch

/-!
# The original 683 instructions with arbitrary old workspace

The placement uses the existing allocation, two-instruction save,
correction pass and cleanup fragments at their actual physical PCs.
The old scratch may contain any signed values.
-/
namespace CVPRelease.FinishRate

open LinftySVP.Algorithm (State Program run)
open CorrSpace (Plan)
open ScoreRAM (clearedX clearedV)
open FlagImage (Local)
open CVPBase.Distance (denominator)

variable {c : Call} {r : ℚ} {s v w y l u z : State} {H : Program} {k j : ℕ}

abbrev Call.cfg (c : Call) := c.p.config c.m c.n c.K c.R
abbrev Call.stop (c : Call) := c.p.stop c.m c.n c.K c.R
noncomputable abbrev Call.out (c : Call) (r : ℚ) :=
  Lists.finish c.A c.t r (CleanSetup.margin c.desc) c.d c.a c.us c.raw

/-- The same entry ports as ListReturn.Start, with arbitrary memory at
and above the free pointer. -/
structure Ready (c : Call) (r : ℚ) (s : State) : Prop where
  entry : CorrSpace.Entry c.p c.A c.t c.us c.raw s.mem
  matrix : 258 ≤ c.p.matrix
  target : 258 ≤ c.p.target
  cap : c.p.cap = CleanList.cap c.A c.d r
  allowance : s.mem 130 = (c.a:ℤ)
  depth : s.mem 131 = (c.d:ℤ)
  common : s.mem 132 = (denominator c.A c.t:ℤ)
  num : s.mem 133 = c.b
  den : s.mem 134 = c.q
  pos : 0 < c.q
  live : s.halted = false
  site : c.pc = s.pc

/-- The intermediate states are after allocation, backup, zero-fill,
adapter and correction. The two variable durations are the actual batch
and guarded selection durations. -/
structure Path (c : Call) (H : Program) (s v w y l u z : State) (k j : ℕ) : Prop where
  entry : CorrSpace.Entry c.p c.A c.t c.us c.raw s.mem
  site : c.pc = s.pc
  alloc : CorrSpace.Execution c.p c.A c.t c.us c.raw H s v
  save : ScheduleRAM.Return H CorrectionLoop.save c.stop.size 2 {20,135} v w
  pass : CorrPass.Execution c.cfg c.A c.t c.us c.raw c.p.roots c.p.free H w y l u k
  clean : CleanSetup.Placed (u.pc+381) c.desc c.A c.t (clearedX c.A c.t) (clearedV c.A c.t)
    c.survivors H u z j

theorem pass_entry (e : CorrSpace.Entry c.p c.A c.t c.us c.raw s.mem)
    (f : CorrSpace.Execution c.p c.A c.t c.us c.raw H s v)
    (g : ScheduleRAM.Return H CorrectionLoop.save c.stop.size 2 {20,135} v w) :
    CorrPass.Entry c.cfg c.A c.t c.us c.raw c.p.roots c.p.free w.mem := by
  have order := c.p.order c.m c.n c.K c.R
  have low := e.bounds.high
  have upper (i : ℕ) (lo : 257 ≤ i) : w.mem i = v.mem i := g.frame _ (by simp; omega)
  have initial := f.output.raw
  refine ⟨⟨?_,initial.space,?_,?_,?_⟩,⟨?_,?_,?_⟩,f.output.buffers,?_⟩
  · have regs := initial.ports
    constructor <;> rw [g.frame _ (by decide)]
    all_goals first | exact regs.rows | exact regs.cols | exact regs.base | exact regs.matrix | exact regs.target | exact regs.moves | exact regs.number | exact regs.budget
  · intro i j
    exact (upper _ (by simp only [Call.cfg, Plan.config]; omega)).trans (initial.matrix i j)
  · intro i
    exact (upper _ (by simp only [Call.cfg, Plan.config]; omega)).trans (initial.target i)
  · intro i x hi j
    exact (upper _ (by simp only [Call.cfg, Plan.config]; omega)).trans (initial.moves i x hi j)
  · exact (g.frame _ (by decide)).trans f.output.extra.input
  · exact (g.frame _ (by decide)).trans f.output.extra.count
  · exact (g.frame _ (by decide)).trans f.output.extra.output
  · intro i x hi j
    have := e.bounds.roots
    exact (upper _ (by omega)).trans (f.output.rows i x hi j)

theorem clean_entry (h : Ready c r s)
    (f : CorrSpace.Execution c.p c.A c.t c.us c.raw H s v)
    (g : ScheduleRAM.Return H CorrectionLoop.save c.stop.size 2 {20,135} v w)
    (ptr : w.mem 135 = (c.stop:ℤ))
    (pass : CorrPass.Execution c.cfg c.A c.t c.us c.raw c.p.roots c.p.free H w y l u k) :
    CleanSetup.High c.desc c.survivors.length c.m c.n ∧
      CleanSetup.Input c.desc (clearedX c.A c.t) (clearedV c.A c.t) c.survivors u.mem := by
  have kept := pass.retained le_rfl pass.supported
  have bounds := h.entry.bounds
  have room := c.p.order c.m c.n c.K c.R
  have low := bounds.high
  have top : c.p.free ≤ c.stop := by unfold Call.stop; omega
  have high : FlagBank.Before c.p.free s.mem u.mem := by
    intro i lo hi
    exact (kept.gap _ (by omega) (hi.trans_le room.1) (.inl hi)).trans
      ((g.frame _ (by simp; omega)).trans ((bounds.protected f.frame).prior _ (by omega) hi))
  have bank (i : ℕ) (lo : 120 ≤ i) (hi : i ≤ 255) (ne : i ≠ 135) : u.mem i = s.mem i :=
    (kept.bank _ (by omega) (by omega)).trans ((g.frame i (by simp; omega)).trans
      (f.frame i (by rw [CorrSpace.mem_writes]; unfold Call.R Call.K at room; omega)))
  have le : c.survivors.length ≤ c.R := List.length_filterMap_le ..
  refine ⟨⟨h.matrix,h.target,bounds.high,bounds.matrixEnd.trans top,bounds.targetEnd.trans top,
    (Nat.add_le_add_left (Nat.mul_le_mul_right c.n le) c.p.free).trans
      (show c.p.base c.n c.R ≤ c.stop by unfold Call.stop; omega)⟩, ?_⟩
  have args := h.entry.args
  have operands : CleanSetup.Scoring c.desc (clearedX c.A c.t) (clearedV c.A c.t) u.mem :=
    ⟨(bank _ (by decide) (by decide) (by decide)).trans args.rows,
      (bank _ (by decide) (by decide) (by decide)).trans args.cols,
      (bank 122 (by decide) (by decide) (by decide)).trans args.matrix,
      (bank 123 (by decide) (by decide) (by decide)).trans args.target,
      (bank 130 (by decide) (by decide) (by decide)).trans h.allowance,
      (bank 131 (by decide) (by decide) (by decide)).trans h.depth,
      (bank 132 (by decide) (by decide) (by decide)).trans h.common,
      (bank 133 (by decide) (by decide) (by decide)).trans h.num,
      (bank 134 (by decide) (by decide) (by decide)).trans h.den,
      (kept.bank _ (by decide) (by decide)).trans ptr,
      FlagBank.table h.entry.matrix h.matrix bounds.matrixEnd high,
      fun i => (high _ (h.target.trans (Nat.le_add_right ..))
        ((Nat.add_lt_add_left i.isLt _).trans_le bounds.targetEnd)).trans (h.entry.target i)⟩
  exact operands.input (pass.batch.fixed le_rfl pass.batch.supported).2.1.output
    pass.dense.1 pass.dense.2.2.1

/-- Place all phases in the same host. The original clean tail premise
is unnecessary for the dense table, checked count and returned cursor. -/
theorem path (h : Ready c r s)
    (here : Guest.Placed H s.pc (ListReturn.program s.pc)) :
    ∃ v w y l u z k j, Path c H s v w y l u z k j ∧
      CleanSetup.Output c.desc c.survivors.length (c.out r) z.mem ∧
      TrimRAM.readRows c.n z.mem = c.out r := by
  unfold ListReturn.program at here
  have front := Compile.placed_left here
  unfold CorrectionLoop.program at front
  obtain ⟨v,f⟩ := CorrSpace.space_placed h.entry h.live (Compile.placed_left front)
  have av : v.pc = s.pc+66 := f.pc
  have more := Compile.placed_right front
  rw [CorrSpace.length, ← av] at more
  obtain ⟨w,g,ptr⟩ := CorrectionLoop.backup f.output.extra.next f.live (Compile.placed_left more)
  have part := Compile.placed_right more
  have aw : w.pc = s.pc+68 := by rw [g.next,av]
  rw [show (ScheduleRAM.code (LinftySVP.Layered.block CorrectionLoop.save) v.pc).length = 2
    from rfl, ← g.next, ← aw] at part
  obtain ⟨y,l,u,k,pass⟩ := CorrPass.run_pass part g.live (pass_entry (c := c) h.entry f g)
  obtain ⟨lay,data⟩ := clean_entry h f g ptr pass
  have au : u.pc = s.pc+302 := by rw [pass.pc,aw]
  have last := Compile.placed_right here
  rw [CorrectionLoop.length, ← au] at last
  have eq : c.survivors = CleanSetup.survivors c.desc c.A c.t r c.us c.raw := by
    unfold Call.survivors
    rw [h.cap]
    rfl
  obtain ⟨z,j,res,out,read,_⟩ := CleanSetup.consumer eq lay data
    (Represent.canonical c.A c.t) h.pos pass.live last
  rw [CleanList.program_eq] at out
  exact ⟨v,w,y,l,u,z,k,j,⟨h.entry,h.site,f,g,pass,res⟩,out,read⟩

#print axioms ListReturn.program
#print axioms path
end CVPRelease.FinishRate
