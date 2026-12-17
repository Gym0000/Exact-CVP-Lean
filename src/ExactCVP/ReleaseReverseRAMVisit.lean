import ExactCVP.ReleaseReverseRAMPlaced

/-!
# Physical call intervals

A schedule assigns a start and duration to each active coordinate.
Both are measured in actual instructions of the host from the given
entry state. The intervals are strictly separated, in descending order.
-/

namespace CVPRelease.ReverseRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open ScalarBounds (tapeBound ratBits)
open IntegerReverse (program before tapeBits)
open LinftySVP.Algorithm (run_add)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

open CVP.BinaryFiber CVPBase RationalChart

variable {d r D k w p H Y left : ℕ} {a : Bases} {W : Window} {m u : Memory}
  {x : Problem d r D k w p}

variable {P : Program} {s v z : State} {target fuel start len : ℕ}

/-- The handoff to the center and the return of register 244 at an
actual occurrence of the combined call in the host program. -/
structure Call (W : Window) (P : Program) (x : Problem d r D k w p) (a : Bases)
    (H Y : ℕ) (i : Fin k) (v z : State) (len : ℕ) : Prop where
  code : At P v.pc (fragment ctl (lowered CenterRAM.callText) v.pc)
  live : v.halted = false
  regs : Registers a (15*d+r) (rowAt a.rows (15*d+r) k (i.val+1)) i.val w p v.mem
  ready : Ready W x a H Y i v.mem
  path : Steps W CenterRAM.callText v.mem z.mem len
  span : Span W P.length P v z len
  pre : PrefixIn CenterRAM.callText v.mem len CenterRAM.callWrites
  frame : SameOutside CenterRAM.callWrites v.mem z.mem
  count : len ≤ CenterRAM.callTicks (CenterRAM.levelTicks (15*d+r) H Y p)
    (Y + centerGrowth (15*d+r) H p) p
  pc : z.pc = v.pc+348
  running : z.halted = false
  sample : CenterRAM.Coordinate w p a.src (Y + centerGrowth (15*d+r) H p) x.q x.c x.tape i z.mem
  small : bits (z.mem 244) ≤ Y + outputGrowth (15*d+r) H p

def Visit (W : Window) (P : Program) (target : ℕ) (s : State)
    (x : Problem d r D k w p) (a : Bases) (H Y : ℕ) (i : Fin k) (start len : ℕ) : Prop :=
  ∃ v z, run P start s = PMF.pure v ∧ v.pc = target ∧ Call W P x a H Y i v z len

def Schedule (W : Window) (P : Program) (target : ℕ) (s : State)
    (x : Problem d r D k w p) (a : Bases) (H Y left fuel : ℕ) : Prop :=
  ∃ start len : Fin k → ℕ,
    (∀ i, i.val < left → Visit W P target s x a H Y i (start i) (len i) ∧
      start i + len i ≤ fuel) ∧
    ∀ i j : Fin k, i < j → j.val < left → start j + len j < start i

theorem Visit.prepend {i : Fin k} {n : ℕ} (path : run P n s = PMF.pure v)
    (h : Visit W P target v x a H Y i start len) :
    Visit W P target s x a H Y i (n+start) len := by
  obtain ⟨u, y, read, data⟩ := h
  exact ⟨u, y, by rw [run_add, path, PMF.pure_bind]; exact read, data⟩

theorem Visit.finish {i : Fin k} (h : Visit W P target s x a H Y i start len) :
    ∃ v z, run P start s = PMF.pure v ∧ run P (start+len) s = PMF.pure z ∧
      v.pc = target ∧ Call W P x a H Y i v z len := by
  obtain ⟨v, z, read, pc, call⟩ := h
  exact ⟨v, z, read, by rw [run_add, read, PMF.pure_bind]; exact call.span.run, pc, call⟩

theorem Schedule.prepend {n : ℕ} (path : run P n s = PMF.pure v)
    (h : Schedule W P target v x a H Y left fuel) :
    Schedule W P target s x a H Y left (n+fuel) := by
  obtain ⟨j, l, visit, order⟩ := h
  refine ⟨fun i => n+j i, l, fun i hi => ⟨(visit i hi).1.prepend path, ?_⟩, ?_⟩
  · exact (Nat.add_assoc ..).trans_le (Nat.add_le_add_left (visit i hi).2 _)
  · intro i r lt hi
    rw [Nat.add_assoc]
    exact Nat.add_lt_add_left (order i r lt hi) _

theorem Schedule.cons (i : Fin k) {n : ℕ}
    (here : Visit W P target s x a H Y i start len) (beforeBack : start+len < n)
    (path : run P n s = PMF.pure v) (h : Schedule W P target v x a H Y i.val fuel) :
    Schedule W P target s x a H Y (i.val+1) (n+fuel) := by
  obtain ⟨j, l, visit, order⟩ := h
  refine ⟨fun r => if r = i then start else n+j r, fun r => if r = i then len else l r, ?_, ?_⟩
  · intro r hr
    by_cases e : r = i
    · subst r
      simp only [ite_true]
      exact ⟨here, by omega⟩
    · have lt : r.val < i.val := by have := Fin.val_ne_of_ne e; omega
      simp only [ite_eq_right e]
      exact ⟨(visit r lt).1.prepend path,
        (Nat.add_assoc ..).trans_le (Nat.add_le_add_left (visit r lt).2 _)⟩
  · intro r t lt ht
    have ne : r ≠ i := by omega
    simp only [ite_eq_right ne]
    by_cases e : t = i
    · subst t
      simp only [ite_true]
      omega
    · have hl : t.val < i.val := by have := Fin.val_ne_of_ne e; omega
      simp only [ite_eq_right e, Nat.add_assoc]
      exact Nat.add_lt_add_left (order r t lt hl) _

#print axioms Schedule.cons
#print axioms Visit.finish

end CVPRelease.ReverseRAM
