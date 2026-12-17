import ExactCVP.ReleaseAuxFinishInit
import ExactCVP.ReleaseAuxFinishLoop

/-! The 34-instruction save and argument conversion followed by the
87-instruction forest setup. The unused raw reservation can be dirty. -/

namespace CVPRelease.AuxFinish

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt RowAt)
open Spec (Basis Coeff)
open ForestLoop (Batch cursor)

open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open ForestArgs (emitArgs)
open FlagImage (Local)

def bootText : Text := .seq initText ForestArgs.text
def bootProgram (pc : ℕ) : Program := fragment ctl (lowered bootText) pc
def bootWrites (F : ℕ) := initWrites F ∪ ForestArgs.writes
def bootWindow (F l i w n : ℕ) :=
  TabAllocate.common (initWindow F l i w) (ForestArgs.window (emitArgs n l i (F+8)))

theorem boot_size : (lowered bootText).size = 121 := rfl
theorem boot_clean : coinFree (lowered bootText) = true :=
  coinFree_seq init_clean ForestArgs.text_clean

theorem boot_length (pc : ℕ) : (bootProgram pc).length = 121 := by
  rw [bootProgram,LinftySVP.Algorithm.Structured.fragment_length,boot_size]

def bootTicks (F l i n : ℕ) := 34 + ForestArgs.ticks (emitArgs n l i (F+8))
def bootClock (F pc l i w n : ℕ) :=
  initClock F pc l i w + ForestArgs.timeBudget (emitArgs n l i (F+8)) (pc+34)

variable {P : Program} {s a u : State} {m l F i : ℕ} {D : Problem m l}

/-- The paid initializer by itself. Its correctness is unconditional on
any tail being zero. -/
structure Initialized (P : Program) (D : Problem m l) (F i : ℕ) (s a : State) : Prop where
  mem : a.mem = prepared s.mem
  post : Installed D F i s.mem a.mem
  path : TabSelect.Segment (initWindow F l i (D.width [])) (s.pc+34) initText
    P s a 34 34 (initWrites F)
  written : WritePrefix P s 34 (initWrites F)
  bill : DenomRAM.Billed P s a 34
  words : PrefixBounds P s 34 (F+8) (initLimit F s.pc l i (D.width []))
  trace : TabSelect.WordTrace P s 34 (2 * initLimit F s.pc l i (D.width []) + 1)
  time : a.time ≤ s.time + initClock F s.pc l i (D.width [])

theorem initialize_at (h : Input D F i s.mem) (live : s.halted = false)
    (site : At P s.pc (initProgram s.pc)) : ∃ a, Initialized P D F i s a := by
  obtain ⟨run,post⟩ := init_exact h
  obtain ⟨a,seg,mem⟩ := TabSelect.segment_exact (L := s.pc+34) run.toExactRun le_rfl live site le_rfl
  obtain ⟨width,cost⟩ := init_bounds F s.pc l i (D.width [])
  exact ⟨a,mem,mem.symm ▸ post,seg,run.writes P s rfl live site,
    QueryRAM.billed run.toExactRun init_clean live site seg.span.run seg.live,
    seg.span.prefix.mono le_rfl width,
    run.bounded _ ((width_mono ..).trans width) P s rfl live site,seg.span.time.trans (Nat.add_le_add_left cost _)⟩

theorem Initialized.prefixes (h : Initialized P D F i s a) :
    ∀ j ≤ 34, ∀ v ∈ (run P j s).support, SameOutside (initWrites F) s.mem v.mem ∧
      Kept F s.mem v.mem ∧ ∀ q, F+8 ≤ q → v.mem q = s.mem q := by
  intro j le v hv
  have fr := h.written.frame j le v hv
  exact ⟨fr,init_frame h.post.saved.high fr⟩

/-- Both deterministic returns, the exact concatenation and its bill. -/
structure Booted (P : Program) (D : Problem m l) (F i : ℕ) (s a u : State) : Prop where
  init : Initialized P D F i s a
  setup : ForestArgs.Returned P a (emitArgs D.c.n₀ l i (F+8)) u
  exactRun : ExactRun (bootWindow F l i (D.width []) D.c.n₀) bootText s.mem u.mem
    (bootTicks F l i D.c.n₀) (bootWrites F)
  path : run P (bootTicks F l i D.c.n₀) s = PMF.pure u
  pc : u.pc = s.pc+121
  written : WritePrefix P s (bootTicks F l i D.c.n₀) (bootWrites F)
  bill : DenomRAM.Billed P s u (bootTicks F l i D.c.n₀)
  time : u.time ≤ s.time + bootClock F s.pc l i (D.width []) D.c.n₀

theorem boot (h : Input D F i s.mem) (pos : 0 < D.c.n₀) (live : s.halted = false)
    (site : At P s.pc (bootProgram s.pc)) : ∃ a u, Booted P D F i s a u := by
  obtain ⟨a,init⟩ := initialize_at h live site.first
  have pc : a.pc = s.pc+34 := init.path.pc
  have loc : At P a.pc (ForestArgs.image a.pc) := by rw [pc]; exact site.second
  obtain ⟨u,setup⟩ := ForestArgs.placed loc init.path.live (ForestArgs.emit_valid pos) init.post.args
  let x := emitArgs D.c.n₀ l i (F+8)
  let W := bootWindow F l i (D.width []) D.c.n₀
  have last : ExactRun (ForestArgs.window x) ForestArgs.text a.mem u.mem
      (ForestArgs.ticks x) ForestArgs.writes := ⟨setup.steps,setup.frame,setup.pre⟩
  have part := PeelRAM.widen (W := W) init.path.actual (le_max_left ..) (le_max_left ..)
  have rest := PeelRAM.widen (W := W) last (le_max_right ..) (le_max_right ..)
  have both := TabAllocate.ExactRun.join part rest
  have run := LayerJoin.follow init.path.span.run setup.law
  refine ⟨a,u,init,setup,both,run,setup.pc.trans (by rw [pc]),
    both.writes P s rfl live site,QueryRAM.billed both boot_clean live site run setup.live,?_⟩
  have time := setup.time.trans (Nat.add_le_add_right init.time _)
  rw [pc, Nat.add_assoc] at time
  exact time

namespace Booted

variable (h : Booted P D F i s a u)
include h

theorem runs : Runs (bootWindow F l i (D.width []) D.c.n₀) bootText s.mem
    (bootTicks F l i D.c.n₀) (bootWrites F)
    (fun v => ForestArgs.Live (emitArgs D.c.n₀ l i (F+8)) v ∧ D.Saved F v) := by
  refine h.exactRun.runs ⟨h.setup.result,h.init.post.saved.keep (G := F+8) le_rfl ⟨?_,?_⟩⟩
  · intro j lo hi
    exact h.setup.frame _ (by rw [ForestArgs.mem_writes]; omega)
  · exact fun j lo _ => h.setup.high j lo

theorem ticks : bootTicks F l i D.c.n₀ ≤ bootClock F s.pc l i (D.width []) D.c.n₀ :=
  Nat.le_of_add_le_add_left ((PublicCopy.live_ticks
    (by rw [h.path];simp : u ∈ (run P (bootTicks F l i D.c.n₀) s).support) h.setup.live).trans h.time)

theorem paid : Local P s u (bootClock F s.pc l i (D.width []) D.c.n₀) :=
  ⟨⟨_,h.ticks,h.path⟩,h.time,h.setup.live⟩

theorem prefixes : ∀ j ≤ bootTicks F l i D.c.n₀, ∀ v ∈ (run P j s).support,
    Kept F s.mem v.mem ∧ ∀ q, F+8 ≤ q → v.mem q = s.mem q := by
  intro j le v hv
  have fr := h.written.frame _ le _ hv
  have := h.init.post.saved.high
  refine ⟨⟨?_,?_⟩,?_⟩ <;> intro q <;> intros <;> apply fr <;>
    simp only [bootWrites,initWrites,touched,repackWrites,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton,mem_rg,ForestArgs.mem_writes] <;> omega

theorem entry (pos : 0 < D.c.n₀)
    (clean : Guest.Clean (emitArgs D.c.n₀ l i (F+8)).frontier s.mem) (step : ℕ) :
    let t := Batch.fromArgs (emitArgs D.c.n₀ l i (F+8))
    ForestLoop.AtPC t (prepared s.mem) step (s.pc+121) t.count [] u := by
  let x := emitArgs D.c.n₀ l i (F+8)
  have high : 265 ≤ x.f := h.init.post.saved.high.trans (Nat.le_add_right F 8)
  have tail : Guest.Clean x.frontier u.mem := by
    intro j lo
    have le : x.f ≤ j := (Nat.le_add_right ..).trans lo
    exact (h.prefixes _ le_rfl u (by rw [h.path];simp)).2 j le |>.trans (clean _ lo)
  have r := ForestLoop.Ready.boot x (ForestArgs.emit_valid pos) high
    h.setup.result.toHeader tail h.setup.live step
  rw [← h.init.mem]
  exact ⟨h.pc,r.live,r.high,r.header,r.control,
    ⟨fun j lo hi => h.setup.frame j (by rw [ForestArgs.mem_writes]; omega),
      fun j lo _ => h.setup.high j lo⟩,r.clean,r.count,r.room,r.low,r.top⟩

end Booted

#print axioms bootText
#print axioms bootProgram
#print axioms initialize_at
#print axioms boot
#print axioms Booted.runs
#print axioms Booted.entry
end CVPRelease.AuxFinish
