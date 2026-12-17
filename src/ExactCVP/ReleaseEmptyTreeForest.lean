import ExactCVP.ReleaseEmptyTreeCoins

/-! # The forest initializer and the first tree

The initializer allocates the concatenation before the matrix. The same
interface works at an auxiliary rank with no left block in the shear.
-/

namespace CVPRelease.EmptyTree
open LinftySVP.Algorithm (Memory Program State run run_add bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP CVP.BinaryFiber CVP.IntegerAveraging
open FlagImage (Stage Local)
open CVPRelease.Flow (Exit Segment)
open Guest (Clean)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

def initialArgs (f : ForestArgs.Args) : Args :=
  ⟨f.d,f.tail,f.j,f.arrivals,f.frontier,f.cap,0,f.f,f.reps⟩

def initialized : Text := .seq ForestArgs.text program

theorem initialized_size : (lowered initialized).size = 1278 := rfl

variable {f : ForestArgs.Args} {m old : Memory} {s z : State} {P : Program}

theorem first_rank (valid : f.Valid) : (initialArgs f).n = f.l := f.split_eq valid

theorem first_input (h : ForestArgs.Handoff f old m) (zero : old 150 = 0)
    (hi : 265 ≤ f.frontier) (clean : Clean f.frontier old) :
    Input (initialArgs f) m ∧ Room (initialArgs f) [] m := by
  refine ⟨⟨h.split,h.suffix,h.inner,h.records,h.free,h.limit,h.used,h.base,h.remaining,
    (h.frame 150 (by rw [ForestArgs.mem_writes]; decide)).trans zero,hi,?_⟩,
    Room.of_quota (a := initialArgs f) f.reps_pos h.high rfl (wordsAt_nil _ _) ?_⟩
  · intro q b
    change f.frontier ≤ q at b
    exact (ForestArgs.high_frame h.frame q (by omega)).trans (clean q b)
  · rw [first_rank h.valid]
    change f.f+(0+f.cap)*f.l ≤ f.f+f.reps*f.cap*f.l
    rw [Nat.zero_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ f.reps_pos)) _

theorem reserve_all (valid : f.Valid) :
    (initialArgs f).base+((initialArgs f).old+(initialArgs f).left*(initialArgs f).B)*
      (initialArgs f).n ≤ (initialArgs f).p := by
  rw [first_rank valid]
  change f.f+(0+f.reps*f.cap)*f.l ≤ f.f+f.reps*f.cap*f.l
  rw [Nat.zero_add]

/-- First-tree execution from the raw forest ports. Only the tail *after*
the reserved concatenation has to be clean. -/
theorem first (input : ForestArgs.Input f s.mem) (valid : f.Valid) (hf : 256 < f.f)
    (hi : 265 ≤ f.frontier) (zero : s.mem 150 = 0) (clean : Clean f.frontier s.mem)
    (live : s.halted = false) (site : At P s.pc (image initialized s.pc)) :
    let a := initialArgs f
    ∃ z μ, ForestArgs.Returned P s f z ∧
      Stage P s (ForestArgs.ticks f+ForestArgs.timeBudget f s.pc+a.charge P.length (s.pc+87))
        a.law (Returned a [] z) μ ∧
      (∀ y ∈ μ.support, y.state.pc = s.pc+1278 ∧
        y.state.mem 119 = ((f.reps-1 : ℕ) : ℤ) ∧
        AppendRoots.readback a.n y.state.mem = a.roots y.value ∧
        (1 < f.reps → Room (a.advance y.value) ([]++a.roots y.value) y.state.mem) ∧
        (∀ i, 256 < i → i < f.f → y.state.mem i = s.mem i) ∧
        ∀ i, (140 ≤ i ∧ i ≤ 159) ∨ (240 ≤ i ∧ i < 256) → y.state.mem i = s.mem i) := by
  intro a
  obtain ⟨z,r⟩ := ForestArgs.placed site.first live valid input
  obtain ⟨h,room⟩ := first_input (r.handoff valid hf) zero hi clean
  have installed : At P z.pc (code z.pc) := by rw [r.pc]; exact site.second
  obtain ⟨v,out,final,copied,ret,delay,run⟩ := placed h room r.live installed
  have pre : Local P s z (ForestArgs.ticks f+ForestArgs.timeBudget f s.pc) :=
    ⟨⟨_,Nat.le_add_right ..,r.law⟩,r.time.trans (Nat.add_le_add_left (Nat.le_add_left ..) _),r.live⟩
  obtain ⟨μ,step⟩ := run.stage.before pre
  rw [r.pc] at step
  refine ⟨z,μ,r,step,?_⟩
  intro y hy
  have post := (step.post y hy).1
  refine ⟨by rw [post.pc,r.pc],post.input.remaining,
    post.controller.read.trans (List.nil_append _),
    fun pos => post.more pos (reserve_all valid),?_,?_⟩
  · intro i high earlier
    have low : f.f ≤ a.dst := Nat.le_add_right ..
    have bound : f.f ≤ a.p := f.front_le
    exact (post.high high (.inl (earlier.trans_le bound)) (.inl (earlier.trans_le low))).trans
      (r.high i high)
  · intro i b
    have keep : Bank i := b.elim (fun h => caller h.1 h.2) (fun h => protected_bank h.1 h.2)
    exact (post.frame i (writes_bank hi hf keep)).trans
      (r.frame i (by rw [ForestArgs.mem_writes]; omega))

/-- The internal table parameters use rank l, even if it is zero or
equal to the original rank. -/
theorem auxiliary (n l i p : ℕ) :
    let a := initialArgs (ForestArgs.emitArgs n l i p)
    a.d = 0 ∧ a.r = l ∧ a.draw.area = 0 ∧ a.n = l ∧
    a.left = Cover.repetitions l (Regime.pad n) (6+Regime.logarithm n) ∧
    a.u = 2^(l+4*Regime.pad n) ∧ a.B = 2^(l+4*Regime.pad n) := by
  intro a
  refine ⟨rfl,rfl,Nat.zero_mul l,?_,ForestArgs.emit_reps,ForestArgs.emit_caps⟩
  change 0+l = l
  exact Nat.zero_add _

#print axioms initialized
#print axioms first_input
#print axioms first
#print axioms auxiliary
end CVPRelease.EmptyTree
