import ExactCVP.ReleaseZeroMarksLaw

/-! # Joining deterministic and randomized mark producers

The two branches share a single continuation PC. The positive side is
entered with unchanged memory, after one charged transition. A supplied
preparation may choose a different output base and a larger write set.
-/

namespace CVPRelease.ZeroMarks

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LeafBatch (Row Header)
open CVPRelease.Flow (Segment Exit)
open CVP.BinaryFiber
open Guest (Clean)


variable {P : Program} {s z : State} {yes t : Text} {E : Finset ℕ}
    {N F G n u B ticks price d r D c : ℕ} {f : Front.Bits B → Row n}
    {μ : PMF (Exit (List (Row n)))}

/-- A physical producer endpoint. The write trace stops at the actual
return tick of this sample, including when that tick is random. -/
structure Delivered (t : Text) (P : Program) (s : State) (F n u price : ℕ)
    (E : Finset ℕ) (x : Exit (List (Row n))) : Prop where
  pc : x.state.pc = s.pc + (lowered t).size
  live : x.state.halted = false
  rows : Rows F n u x.value x.state.mem
  frame : SameOutside E s.mem x.state.mem
  time : x.state.time ≤ s.time + price
  route : LeafBatch.Route P s.pc x.state.pc E s x.state x.ticks

structure Produced (t : Text) (P : Program) (s : State) (F n u ticks price : ℕ)
    (E : Finset ℕ) (f : Front.Bits B → Row n) (μ : PMF (Exit (List (Row n)))) : Prop where
  segment : Segment P s ticks μ
  law : μ.map Exit.value = marks f u
  done : ∀ x ∈ μ.support, Delivered t P s F n u price E x

theorem Produced.read (h : Produced t P s F n u ticks price E f μ) :
    μ.map (fun x => LeafBatch.read n x.state.mem) = marks f u :=
  (LeafBatch.map_on (fun x hx => (h.done x hx).rows.read)).trans h.law

theorem Produced.flat (h : Produced t P s F n u ticks price E f μ) :
    μ.map (fun x => LeafBatch.flat x.state.mem) = (marks f u).map (List.flatMap vw) := by
  rw [← h.law,PMF.map_comp]
  exact LeafBatch.map_on fun x hx => (h.done x hx).rows.flat

theorem Produced.account (h : Produced t P s F n u ticks price E f μ)
    (x : Exit (List (Row n))) (hx : x ∈ μ.support) :
    x.ticks ≤ ticks ∧ x.state ∈ (run P x.ticks s).support ∧
    ∃ q ops, LeafBatch.Trace P s.pc x.state.pc E s x.state x.ticks q ops ∧
      x.state.time = s.time + ∑ i ∈ Finset.range x.ticks, instructionCost (q i).mem (ops i) ∧
      (∑ i ∈ Finset.range x.ticks, instructionCost (q i).mem (ops i)) ≤ price := by
  have d := h.done x hx
  obtain ⟨q,ops,tr⟩ := d.route.trace
  exact ⟨h.segment.bounded x hx,h.segment.physical x hx,q,ops,tr,
    (tr.fees d.time).1,(tr.fees d.time).2.1⟩

theorem fixed {α : Type} (value : α) (eq : run P ticks s = PMF.pure z) :
    Segment P s ticks (PMF.pure (Exit.mk value z ticks)) := by
  have a := (CVPRelease.Flow.at_entry P z value).prepend eq
  rw [Nat.add_zero,PMF.pure_map] at a
  exact a

theorem Empty.produced (h : Empty yes P s z F n u) (law : marks f u = PMF.pure (zeros n u)) :
    Produced (gate yes) P s F n u 9 (emptyCost yes s.pc F n u) emptySet f
      (PMF.pure (Exit.mk (zeros n u) z 9)) := by
  refine ⟨fixed _ h.returned,(PMF.pure_map ..).trans law.symm,?_⟩
  intro x hx
  obtain rfl := (PMF.mem_support_pure_iff ..).mp hx
  exact ⟨h.path.pc,h.path.live,h.output,h.path.frame,h.time,h.route⟩

def testCost (pc N : ℕ) := 9 + ScalarBounds.bits (pc+9) + ScalarBounds.bits N

theorem positive_entry (a : Input N F n u s.mem) (pos : 0 < N) (live : s.halted = false)
    (code : At P s.pc (image (gate yes) s.pc)) :
    ∃ x, run P 1 s = PMF.pure x ∧ x.mem = s.mem ∧ x.halted = false ∧
      x.pc = s.pc+9 ∧ x.time = s.time + testCost s.pc N ∧ At P x.pc (image yes x.pc) := by
  let x := testState 221 (s.pc+9) s
  have on : 0 < s.mem 221 := by rw [a.children]; omega
  have pc : x.pc = s.pc+9 := by simp [x,LinftySVP.Algorithm.Structured.testState_pc,on]
  refine ⟨x,test_run live (first code),rfl,rfl,pc,?_,?_⟩
  · change s.time + (9 + addressBits (s.pc+9) + bits (s.mem 221)) = _
    rw [testCost,a.children,ScalarBounds.bits_eq_size,ScalarBounds.bits_eq_size]
    rfl
  · rw [pc]
    exact (Returning.if_parts code).2.2.2

/-- This hypothesis is needed only for a positive child. It concerns a
real segment starting immediately after the test in the very same host. -/
def Positive (yes : Text) (P : Program) (s : State) (G n u ticks price : ℕ)
    (E : Finset ℕ) (f : Front.Bits B → Row n) : Prop :=
  ∀ x : State, x.mem = s.mem → x.halted = false → x.pc = s.pc+9 →
    At P x.pc (image yes x.pc) → ∃ μ, Produced yes P x G n u ticks price E f μ

theorem Produced.after_test {x : State} (h : Produced yes P x G n u ticks price E f μ)
    (live : s.halted = false) (code : At P s.pc (image (gate yes) s.pc))
    (one : run P 1 s = PMF.pure x) (same : x.mem = s.mem) (on : x.halted = false)
    (pc : x.pc = s.pc+9) (time : x.time = s.time + testCost s.pc N) :
    Produced (gate yes) P s G n u (1+ticks) (testCost s.pc N+price) E f
      (μ.map (Exit.after 1)) := by
  refine ⟨h.segment.prepend one,?_,?_⟩
  · rw [PMF.map_comp]
    exact h.law
  intro y hy
  obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  have d := h.done w hw
  have atEnd : w.state.pc = s.pc + (lowered (gate yes)).size := by
    rw [d.pc,pc,gate_size,Nat.add_assoc]
  have jump : LeafBatch.Route P s.pc w.state.pc E s x 1 :=
    LeafBatch.Route.jump live (first code) one on (by rw [atEnd,gate_size]; omega)
  refine ⟨atEnd,d.live,d.rows,same ▸ d.frame,?_,
    jump.seq (d.route.mono (by omega) le_rfl (Finset.Subset.refl _))⟩
  change w.state.time ≤ _
  rw [← Nat.add_assoc,← time]
  exact d.time

theorem positive_placed (a : Input N F n u s.mem) (pos : 0 < N)
    (body : Positive yes P s G n u ticks price E f) (live : s.halted = false)
    (code : At P s.pc (image (gate yes) s.pc)) :
    ∃ μ, Produced (gate yes) P s G n u (1+ticks) (testCost s.pc N+price) E f μ := by
  obtain ⟨x,one,same,on,pc,time,placed⟩ := positive_entry a pos live code
  obtain ⟨μ,h⟩ := body x same on pc placed
  exact ⟨_,h.after_test live code one same on pc time⟩

/-- Select the actual segment bound, price and effects. Nothing about
the positive body is required if the test falls through. -/
theorem join (hi : 256 < F) (a : Input N F n u s.mem) (fresh : Clean F s.mem)
    (zero : N = 0 → marks f u = PMF.pure (zeros n u))
    (body : 0 < N → Positive yes P s G n u ticks price E f)
    (live : s.halted = false) (code : At P s.pc (image (gate yes) s.pc)) :
    ∃ μ, Produced (gate yes) P s (if N = 0 then F else G) n u
      (if N = 0 then 9 else 1+ticks)
      (if N = 0 then emptyCost yes s.pc F n u else testCost s.pc N+price)
      (if N = 0 then emptySet else E) f μ ∧
      (N = 0 → ∃ z, Empty yes P s z F n u ∧ μ = PMF.pure (Exit.mk (zeros n u) z 9)) := by
  by_cases b : N = 0
  · subst N
    obtain ⟨z,e⟩ := empty_placed hi a fresh live code
    exact ⟨_,e.produced (zero rfl),fun _ => ⟨z,e,rfl⟩⟩
  · simp only [b,ite_false]
    have pos := Nat.pos_of_ne_zero b
    obtain ⟨μ,h⟩ := positive_placed a pos (body pos) live code
    exact ⟨μ,h,fun x => False.elim x⟩

theorem from_batch {J : LeafBatch.Job d r D c} {μ : PMF (Exit (List (Row (15*d+r))))}
    (b : J.Valid) (clean : Clean J.stop s.mem) (start : s.pc = J.pc)
    (run : LeafBatch.Batch J P s μ) :
    Produced LeafBatch.text P s J.dst (15*d+r) J.k J.ticks J.time
      (LeafBatch.area J 0 J.k) (J.q.reader.read J.q.M) μ := by
  refine ⟨run.segment,run.distribution.trans (producer_law ..),?_⟩
  intro y hy
  have d := (run.path y hy).result b.layout
  have route := (run.path y hy).route
  have endPc := d.pc
  have fr := d.frame
  refine ⟨by rw [start,LeafBatch.text_size]; exact endPc,d.live,
    ⟨d.ready.header,d.ready.input.destPtr,d.length,d.data.words_zero,?_⟩,fr,d.clock,?_⟩
  · intro l hl
    have away : l ∉ LeafBatch.area J 0 J.k := by
      have := b.layout.high
      have := b.layout.tape
      have := b.layout.tmp
      simp only [LeafBatch.area,J.ptr_zero,Finset.mem_union,mem_rg]
      unfold stop at hl
      omega
    rw [fr l away]
    exact clean l hl
  · rw [start,endPc]
    exact route

/-- Instantiate the positive side with the actual fresh-leaf loop.
Its tape and scratch vector may be dirty. All arrays end by the cursor. -/
theorem producer {J : LeafBatch.Job d r D c} (b : J.Valid) (h : J.Input s.mem)
    (clean : Clean J.stop s.mem) (site : J.pc = s.pc+9) :
    Positive LeafBatch.text P s J.dst (15*d+r) J.k J.ticks J.time
      (LeafBatch.area J 0 J.k) (J.q.reader.read J.q.M) := by
  intro x mem live pc code
  have start := pc.trans site.symm
  obtain ⟨μ,batch,_⟩ := LeafBatch.producer b (mem.symm ▸ h) start live code
  exact ⟨μ,from_batch b (mem.symm ▸ clean) start batch⟩

#print axioms testCost
#print axioms Produced.read
#print axioms Produced.account
#print axioms positive_entry
#print axioms positive_placed
#print axioms join
#print axioms producer

end CVPRelease.ZeroMarks
