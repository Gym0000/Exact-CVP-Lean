import ExactCVP.ReleasePickRowBoundary

/-! Zero columns, a zero-bit ticket, and a concrete joined execution. -/

namespace CVPRelease.PickRow

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open CenterBits
open ScalarBounds (tapeBound)
open IntegerReverse (tapeBits)

variable {n p last : ℕ} {a : Bases} {W : Window} {m : Memory}

/-- At a full cut there are no indirect suffix accesses. The loop still
performs its exit test, and every vector word is unchanged. -/
theorem full_cut {x : Batch n n p last}
    (b : Layout W a n n x.xs.length (x.first+last)) (g : Bounds W x)
    (h : Resident x a m) :
    ∃ z, Ticket.Path W (writes a.vec n n) pickAndCopy m z x.ticks
      (PickTicket.reads a.sums a.src (Suffix.lookup x.tab) x.front) ∧
      Result x a z ∧ ∀ j : Fin n, z (a.vec+j.val) = m (a.vec+j.val) := by
  obtain ⟨z,path,out⟩ := prefix_path b g h
  have empty {y : Fin (n-n) → ℤ} (base : ℕ) : rowReads base y (n-n) le_rfl = [] := by
    generalize eq : n-n = l at y ⊢
    have elim : l = 0 → rowReads base y l le_rfl = [] := by
      rintro rfl
      rfl
    exact elim (by omega)
  rw [Batch.reads_eq, empty, List.append_nil] at path
  have := b.vecHigh
  exact ⟨z,path,out,fun j => kept path.frame (by omega) (by omega)⟩

/-- A total of one costs no tagged words, even when the suffix copy is nonempty. -/
theorem unit_total {k : ℕ} {x : Batch n k p last}
    (b : Layout W a n k x.xs.length (x.first+last)) (g : Bounds W x)
    (h : Resident x a m) (unit : Suffix.total x.tab = 1) :
    Runs W pickAndCopy m (budget n k p x.xs.length 1) (writes a.vec n k)
      (fun z => Result x a z ∧ z 216 = 0 ∧ z 253 = (a.src : ℤ) ∧
        Pilot.B.Tagged z a.src (List.ofFn x.back)) := by
  rw [← unit]
  apply (prefix_runs b g h).result
  intro u _ out
  have zero : x.first = 0 := by rw [Batch.first, Suffix.tapeBits, unit]; exact Nat.mul_zero _
  have front := (PickTicket.first_unit (x := Weights.blocks x.front) unit).2.2
  have ok := out.flag
  erw [Batch.failure, Suffix.attempt, front] at ok
  have addr := out.cursor
  have tape : Pilot.B.Tagged u (a.src+x.first) (List.ofFn x.back) := out.toResident.slice.back
  rw [zero,Nat.add_zero] at addr tape
  exact ⟨out,ok,addr,tape⟩

theorem selected {d r D k : ℕ} (x : Leaf d r D k) : x.problem.y = x.batch.selected := rfl

namespace Boundary

theorem chosen : (test timeout).problem.y = ![-3,1] := by
  rw [selected, batch_eq]
  funext j
  fin_cases j <;> decide

theorem center :
    (test timeout).problem.c 0 (IntegerReverse.before 0 ![3]) = 3 := by
  rw [ReverseRAM.Problem.c, chosen]
  change levelCenter testBasis testKey 0 (by decide : 1 ≤ 15*0+3) (fun _ => Exact.zero)
    ![-3,1] 0 (IntegerReverse.before 0 ![3]) = 3
  decide

private theorem draw_value {q c : ℚ} {n b p : ℕ} {z : ℤ} {t : Scalar.Tape b}
    (h : IntegerReverse.run p q c t = (n,z)) : z = IntegerReverse.draw p q c t :=
  (congrArg Prod.snd h).symm

private theorem draw_three {w p : ℕ} (x : ReverseRAM.Problem 0 3 3 1 w p)
    (hw : w = 1) (hp : p = 1) (hq : x.q 0 = 1)
    (hc : x.c 0 (IntegerReverse.before 0 ![3]) = 3) (ht : x.tape = fun _ => true) :
    x.out = ![3] := by
  subst w p
  apply (IntegerReverse.program_eq_iff ..).mpr
  intro i
  fin_cases i
  change (3 : ℤ) = IntegerReverse.draw 1 (x.q 0) (x.c 0 (IntegerReverse.before 0 ![3]))
    (Scalar.chunk (w := tapeBound 1 1) x.tape (0 : Fin 1))
  rw [hq,hc,ht]
  have draw : (3 : ℤ) = IntegerReverse.draw 1 1 3 (fun _ : Fin (tapeBound 1 1) => true) :=
    draw_value ReverseRAM.mixed_right.2
  exact draw

theorem drawn : (test timeout).problem.out = ![3] := by
  refine draw_three (test timeout).problem ?_ rfl ?_ center ?_
  · change RationalReader.width testBasis (by decide : 1 ≤ 15*0+3) 0 (Exact.integer 1) = 1
    decide
  · change levelWidthSq testBasis testKey 0 (by decide : 1 ≤ 15*0+3) (Exact.integer 1) 0 = 1
    decide
  · rw [Leaf.tape_eq]
    funext i
    rfl

theorem answer : vw (test timeout).problem.answer = [3,-3,1] := by
  rw [ReverseRAM.Problem.answer, drawn, chosen]
  decide

/-- With all bits set, both stages exhaust. Register 216 still reports
the ticket exhaustion, and the reverse sampler uses the copied negative word. -/
theorem joined_dirty (dirty : Memory) :
    let x := test timeout
    ∃ m, Input x bases m ∧ m 253 = dirty 253 ∧ m 256 = dirty 256 ∧
      m 258 = dirty 258 ∧ m 259 = dirty 259 ∧ m 260 = dirty 260 ∧
      Runs (x.joinedWindow bases 1 2) text m (x.joinedCost 1 2) (joinedWrites 258 3 1)
        (fun z => WordsAt z 258 [3,-3,1] ∧ z 215 = 0 ∧ z 216 = 1 ∧ z 253 = 304 ∧
          Shared x bases z) := by
  intro x
  obtain ⟨m,h,old,vec,_⟩ := packed_input x dirty
  refine ⟨m,h,old 253 (by decide) (by decide),old 256 (by decide) (by decide),vec 0,vec 1,vec 2,?_⟩
  apply (joined_runs (packed_separate x) (valid timeout) (small timeout) le_rfl (chart timeout) h).result
  intro z _ out
  have words := out.result.words
  rw [answer] at words
  have reportEq := timeout_report
  simp only [report, Prod.mk.injEq] at reportEq
  have ptr : z 253 = ((280+(test timeout).batch.first : ℕ) : ℤ) := out.cursor
  rw [first_eq] at ptr
  exact ⟨words,out.index.trans (congrArg Nat.cast reportEq.2.1),
    out.flag.trans (congrArg Nat.cast reportEq.2.2.1),ptr,out.shared⟩

end Boundary
end CVPRelease.PickRow
