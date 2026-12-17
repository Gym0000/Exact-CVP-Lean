import ExactCVP.ReleaseAuxFinishBoot

/-! From the original score bank to the returned table on a single
arbitrarily placed host, with the exact setup time included. -/

namespace CVPRelease.AuxFinish

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt RowAt)
open Spec (Basis Coeff)
open ForestLoop (Batch cursor)

open CVP CVP.IntegerAveraging
open ForestLoop (Kernel Single donePC)
open ForestArgs (emitArgs)
open Front (Bits)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open TabAllocate (capacity)

/-- The fixed initializer and setup occupy addresses pc through pc+120.
The body starts at pc+123, two instructions into the reusable loop. -/
def fullProgram (body : Kernel) (pc : ℕ) :=
  bootProgram pc ++ loopProgram body (pc+121)

theorem full_length (body : Kernel) (pc : ℕ) :
    pc + (fullProgram body pc).length = donePC body (pc+121) + 485 := by
  rw [fullProgram,List.length_append,boot_length,← Nat.add_assoc,loop_length]

def batch (n l i F : ℕ) := Batch.fromArgs (emitArgs n l i (F+8))
def confidence (n : ℕ) := 6 + Regime.logarithm n

theorem batch_rank (n l i F : ℕ) : (batch n l i F).n = l := by
  simp [batch,Batch.fromArgs,Batch.n,ForestArgs.Args.tail,emitArgs]

theorem batch_count (n l i F : ℕ) :
    (batch n l i F).count = Cover.repetitions l (Regime.pad n) (confidence n) :=
  ForestArgs.emit_reps

def fullClock (body : Kernel) (t : Batch) (F pc m i n data W step unit : ℕ) :=
  bootClock F pc t.n i data n + loopCost t step unit (pc+121) m (max data W) body

variable {m l i F step unit W B : ℕ} {P : Program} {s a u z : State} {body : Kernel}
  {t : Batch} {D : Problem m t.n} {sample : Bits B → t.Row}

/-- Nothing about the pre-loop memory is universally quantified in the
tree assumption. It is exactly the block evaluation on the input. -/
structure Launch (P : Program) (body : Kernel) (t : Batch) (D : Problem m t.n)
    (F i step unit W : ℕ) (sample : Bits B → t.Row) (s a u : State)
    (μ ν : PMF (Exit (List t.Row))) : Prop where
  batch_eq : t = batch D.c.n₀ t.n i F
  init : Booted P D F i s a u
  entry : ForestLoop.AtPC t (prepared s.mem) step (s.pc+121) t.count [] u
  repeated : Repeated P body t D (prepared s.mem) step unit (s.pc+121)
    (Regime.pad D.c.n₀) (confidence D.c.n₀) W sample u μ ν

theorem launch (ht : t = batch D.c.n₀ t.n i F) (h : Input D F i s.mem)
    (pos : 0 < D.c.n₀) (live : s.halted = false) (tail : Guest.Clean t.start s.mem)
    (hs : ∀ seed, Edge.Fits W (sample seed))
    (site : At P s.pc (fullProgram body s.pc))
    (single : Single P t (prepared s.mem) step unit (s.pc+121) body
      (ProjectForest.one t.j (Regime.pad D.c.n₀) sample)) :
    ∃ a u μ ν, Launch P body t D F i step unit W sample s a u μ ν := by
  unfold fullProgram at site
  obtain ⟨a,u,init⟩ := boot h pos live site.left
  have start : t.start = (emitArgs D.c.n₀ t.n i (F+8)).frontier :=
    (congrArg Batch.start ht).trans (Batch.start_eq _ (ForestArgs.emit_valid pos))
  have entry := init.entry pos (start ▸ tail) step
  change ForestLoop.AtPC (batch D.c.n₀ t.n i F) (prepared s.mem) step (s.pc+121)
    (batch D.c.n₀ t.n i F).count [] u at entry
  rw [← ht] at entry
  have loc := site.right
  rw [boot_length] at loc
  have depth : t.d = 0 := congrArg Batch.d ht
  have count := (congrArg Batch.count ht).trans (batch_count ..)
  have base : t.base = F+8 := congrArg Batch.base ht
  have record : D.Saved (t.base-8) (prepared s.mem) := by
    rw [base,Nat.add_sub_cancel,← init.init.mem]
    exact init.init.post.saved
  obtain ⟨μ,ν,loop⟩ := execute depth count hs record loc single entry
  exact ⟨a,u,μ,ν,ht,init,entry,loop⟩

/-- Actual published rows and free frontier. The two independent arrays
and the entire score descriptor remain resident for subsequent calls. -/
structure Published (D : Problem m l) (s : Memory) (F start last pc : ℕ)
    (zs : List (Coeff l)) (z : State) : Prop where
  pc_eq : z.pc = pc
  live : z.halted = false
  kept : Kept F s z.mem
  saved : D.Saved F z.mem
  count : z.mem 41 = (zs.length : ℤ)
  read : TrimRAM.readRows l z.mem = zs
  cells : TableAt z.mem (z.mem 218).toNat zs.get
  free : z.mem 113 = (cursor z : ℤ)
  clean : Guest.Clean (cursor z) z.mem
  order : zs = D.select (AppendRoots.readback l z.mem)
  actual : ∃ G, start ≤ G ∧ G ≤ last ∧
    D.Handoff (F+8) G (AppendRoots.readback l z.mem) z.mem

variable {μ ν : PMF (Exit (List t.Row))}

namespace Launch
variable (h : Launch P body t D F i step unit W sample s a u μ ν)
include h

theorem base : t.base = F+8 := congrArg Batch.base h.batch_eq

theorem publish {zs : List t.Row}
    (d : Done t D (prepared s.mem) step (donePC body (s.pc+121)+485) zs z) :
    Published D s.mem F t.start (t.last step) (s.pc+(fullProgram body s.pc).length) zs z := by
  have prior : Kept F s.mem (prepared s.mem) := by
    rw [← h.init.init.mem]
    exact h.init.init.post.kept
  refine ⟨d.pc_eq.trans (full_length ..).symm,d.live,prior.trans d.kept (by rw [h.base];omega),
    ?_,d.count,d.read,d.cells,d.free,d.clean,d.ordered,?_⟩
  · have saved := d.saved
    rw [h.base,Nat.add_sub_cancel] at saved
    exact saved
  · obtain ⟨G,lo,hi,out⟩ := d.actual
    rw [h.base] at out
    exact ⟨G,lo,hi,out⟩

theorem stage :
    Stage P s (fullClock body t F s.pc m i D.c.n₀ (D.width []) W step unit)
      (buildLaw D t.j (Regime.pad D.c.n₀) (confidence D.c.n₀) sample)
      (Published D s.mem F t.start (t.last step) (s.pc+(fullProgram body s.pc).length))
      (ν.map (Exit.after (bootTicks F t.n i D.c.n₀))) := by
  have run := h.repeated.stage
  refine ⟨(run.segment.prepend h.init.path).weaken
    (Nat.add_le_add_right h.init.ticks _),?_,?_⟩
  · rw [PMF.map_comp]
    exact run.law
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    obtain ⟨d,time⟩ := run.post x hx
    exact ⟨h.publish d,(time.trans (Nat.add_le_add_right h.init.time _)).trans_eq
      (Nat.add_assoc ..)⟩

/-- Every accepted exit contains an actual guard exit, then a paid
24-instruction reload, then the true allocator execution. -/
theorem split {y : Exit (List t.Row)}
    (hy : y ∈ (ν.map (Exit.after (bootTicks F t.n i D.c.n₀))).support) :
    ∃ x ∈ μ.support, ∃ b j,
      y.ticks = bootTicks F t.n i D.c.n₀ + (x.ticks + (24+j)) ∧
      x.state ∈ (run P x.ticks u).support ∧
      ForestLoop.AtPC t (prepared s.mem) step (donePC body (s.pc+121)) 0 x.value x.state ∧
      Execution P t D x.value x.state b y.state j ∧
      y.value = D.select x.value ∧
      AppendRoots.readback t.n y.state.mem = x.value ∧
      D.width x.value ≤ commonWidth D W ∧
      cursor y.state ≤ F + (8 + growth t step) := by
  obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  obtain ⟨x,hx,link⟩ := h.repeated.link v hv
  obtain ⟨b,j,eq,e⟩ := link.path
  have ready := (h.repeated.loop.post x hx).1
  refine ⟨x,hx,b,j,congrArg (_ + ·) eq,h.repeated.loop.segment.physical _ hx,ready,e,
    link.value,link.read.1,(h.repeated.widths x hx).2,?_⟩
  have le : cursor v.state ≤ t.base + growth t step := (e.end_bound ready.2).2
  rw [h.base,Nat.add_assoc] at le
  exact le

end Launch

#print axioms fullProgram
#print axioms batch
#print axioms launch
#print axioms Launch.stage
#print axioms Launch.split
end CVPRelease.AuxFinish
