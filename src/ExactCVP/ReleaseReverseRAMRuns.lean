import ExactCVP.ReleaseReverseRAMStep

/-! # Both counted loops, with the compiler's control writes -/

namespace CVPRelease.ReverseRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open ScalarBounds (tapeBound ratBits)
open IntegerReverse (program before tapeBits)

open CVP.BinaryFiber CVPBase RationalChart

variable {d r D k w p H Y left : ℕ} {a : Bases} {W : Window} {m u : Memory}
  {x : Problem d r D k w p}

theorem initialize_run (b : Layout W a (15*d+r) k w p H Y) (h : Input x a m) :
    Runs W prologue m (prologueTicks k) (initWrites a.vec k) (Invariant x a k) := by
  have top := (Nat.add_le_add_left x.hk a.vec).trans b.vecEnd
  apply (prologue_run b.vecHigh top h.regs.vecPtr h.regs.count).result
  intro u fr zero
  refine ⟨h.toStatic.frame b.toSeparate (fr.mono (init_subset ..)), ?_, fun j => ?_⟩
  · rw [rowAt_first]
    apply h.regs.frame
    intro j lo hi
    apply fr
    have := b.vecHigh
    simp only [initWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]
    omega
  · rw [ite_eq_right j.isLt.not_ge]
    exact zero j

theorem Invariant.transfer (b : Separate a (15*d+r) k w p)
    (h : Invariant x a left m) : Invariant x a left (m.update ctl 1) := by
  have fr := SameOutside.update_singleton m ctl 1
  refine ⟨h.toStatic.frame b (fr.mono (Finset.singleton_subset_iff.mpr (control_mem ..))),
    h.regs.frame ?_, fun j => (fr _ ?_).trans (h.cells j)⟩
  · intro j lo hi
    exact fr _ (by rw [Finset.mem_singleton]; change j ≠ 256; omega)
  · have := b.vecHigh
    rw [Finset.mem_singleton]
    change a.vec+j.val ≠ 256
    omega

/-- At a guard reached by a back edge the last scalar result is still
available. At the initial guard this extra assertion is vacuous. -/
structure Frontier (x : Problem d r D k w p) (a : Bases) (H Y left : ℕ) (m : Memory) : Prop
    extends Invariant x a left m where
  last : ∀ i : Fin k, i.val = left →
    CenterRAM.Coordinate w p a.src (Y + centerGrowth (15*d+r) H p) x.q x.c x.tape i m

theorem Frontier.transfer (b : Separate a (15*d+r) k w p) (h : Frontier x a H Y left m) :
    Frontier x a H Y left (m.update ctl 1) := by
  have next := h.toInvariant.transfer b
  refine ⟨next, fun i hi => ?_⟩
  have s := h.last i hi
  have keep := SameOutside.update_singleton m ctl 1
  have num := keep 222 (by decide)
  have den := keep 223 (by decide)
  exact ⟨⟨num.trans s.center.num, den.trans s.center.den, by rw [num]; exact s.center.numBits,
    by rw [den]; exact s.center.denBits⟩, (keep 244 (by decide)).trans s.value,
    (keep 246 (by decide)).trans s.attempts, (keep 225 (by decide)).trans s.cursor, next.tags⟩

theorem StepResult.frontier {i : Fin k} (h : StepResult x a H Y i m) :
    Frontier x a H Y i.val m := by
  refine ⟨h.next, fun j hj => ?_⟩
  obtain rfl := Fin.ext hj
  exact h.sample

/-- This entry point also works for a caller that has already cleared
the prefix and wants to omit the prologue. -/
theorem loop_run (b : Layout W a (15*d+r) k w p H Y) (g : Bounds x H Y)
    (h : Invariant x a k m) :
    Runs W loop m (k*(bodyTicks (15*d+r) H Y p+3)+3) (writes a.vec k) (Frontier x a H Y 0) := by
  have init : Frontier x a H Y k m := ⟨h, fun i hi => False.elim (i.isLt.ne hi)⟩
  apply Runs.countdown (r := r[251]) (I := Frontier x a H Y)
    b.room (control_mem ..) b.count init (fun _ _ c => c.regs.count)
    (fun _ _ c => c.transfer b.toSeparate)
  intro i u hi c
  exact (one_step b g ⟨i, hi⟩ c.toInvariant).mono (one_subset ..) le_rfl
    (fun _ _ s => s.frontier)

/-- The entire concatenated vector is resident, along with the row
and tape inputs and the return registers of the final draw, if any. -/
structure Result (x : Problem d r D k w p) (a : Bases) (H Y : ℕ) (m : Memory) : Prop
    extends Frontier x a H Y 0 m where
  words : WordsAt m a.vec (vw x.answer)
  small : ∀ j : Fin (15*d+r), bits (m (a.vec+j.val)) ≤ Y + outputGrowth (15*d+r) H p

theorem Frontier.result (g : Bounds x H Y) (h : Frontier x a H Y 0 m) : Result x a H Y m := by
  have words := h.toInvariant.vector
  refine ⟨h, words, fun j => ?_⟩
  rw [CenterRAM.coord_fields.mp words j]
  exact output_concat g.fields g.suffixBits g.precision g.reservation x.tape j

/-- Full placed-text semantics for any containing window. -/
theorem runs (b : Layout W a (15*d+r) k w p H Y) (g : Bounds x H Y) (h : Input x a m) :
    Runs W text m (ticks (15*d+r) k H Y p) (writes a.vec k) (Result x a H Y) := by
  have start := (initialize_run b h).mono (init_subset ..) le_rfl
    (next := Invariant x a k) (fun _ _ v => v)
  apply start.seq_same
  intro u _ init
  exact (loop_run b g init).result (fun _ _ v => v.result g)

theorem Result.entry (h : Result x a H Y m) (i : Fin k) :
    m (a.vec+i.val) = program w p x.q x.c x.tape i := by
  rw [h.cells, ite_eq_left (Nat.zero_le _)]
  rfl

theorem Result.old (h : Result x a H Y m) (j : Fin (15*d+r-k)) :
    m (a.vec+k+j.val) = x.y j := CenterRAM.coord_fields.mp h.suffix j

theorem Result.pointers (h : Result x a H Y m) :
    Registers a (15*d+r) (a.rows + k*(2+2*(15*d+r))) 0 w p m := h.regs

#print axioms initialize_run
#print axioms loop_run
#print axioms runs
#print axioms Result.entry
#print axioms Result.old

end CVPRelease.ReverseRAM
