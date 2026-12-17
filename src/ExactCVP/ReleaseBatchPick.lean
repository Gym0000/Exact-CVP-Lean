import ExactCVP.ReleaseBatchPickPost

/-!
# Runtime-counted SVP calls, storing all responses and choosing the winner

One code image covers all positive repetition counts and ranks. The placed
program returns the selected row via rank 50 and pointer 53, preserving
the two addresses at 51 and 52 for the completion program.
-/
namespace CVPRelease.BatchPick
open LinftySVP.Algorithm (Program State Memory WellFormed EveryExecution)
open CVPRelease.Flow (Exit Segment)
open Spec (Basis Coeff svpBits Shortest)
open SVPBoost (Tape)
open Split (IntTable)
open ShortestRAM (Cleared)
open scoped ENNReal

variable {H S : Program} {f p out d n m k T x q a buf w : ℕ} {e : ℚ}
    {s : State} {Q : Basis m n} {X : IntTable m n} {z : Exit (Tape n)}
    {μ : PMF (Exit (Tape n))} {pos : 0 < n}

def program (pc : ℕ) (S : Program) :=
  Dyn.program pc S ++ code (pc + (Dyn.program pc S).length)

theorem length (pc : ℕ) (S : Program) : (program pc S).length = 227+16*S.length := by
  rw [program,List.length_append,Dyn.length,code_length]; omega

def ticks (n m L k T : ℕ) := Dyn.ticks n L T k + (3 + ShortestRAM.ticks m n k)

def price (f p pc len w m n k L T : ℕ) :=
  Dyn.price f p pc len k n L T + (cap f (pc+(137+16*len)) w m n k L).time

structure Start (f p out d x q a buf w k : ℕ) (X : IntTable m n) (Q : Basis m n) (s : State)
    : Prop extends Inputs x q a buf f p w k X Q s where
  call : Decode.Start f p out d n s (svpBits Q)
  left : s.mem 125 = (k:ℤ)
  ptr : s.mem 126 = ((a+n*n:ℕ):ℤ)
  rounds : 0 < k

def read (n : ℕ) (v : Memory) := Edge.rowView v (v 53).toNat n

structure Complete (H S : Program) (f p x q a buf w k T : ℕ) (s : State)
    (X : IntTable m n) (Q : Basis m n) (e : ℚ) (pos : 0 < n)
    (μ : PMF (Exit (Tape n))) : Prop where
  physical : Segment H s (ticks n m (svpBits Q).length k T) μ
  law : μ.map Exit.value = SVPBoost.tapes S Q T k
  valid : ∀ y ∈ μ.support,
    ShortestRAM.Result x q a buf (width w (svpBits Q).length) Q X e pos y.value y.state.mem ∧
    y.state.pc = s.pc+(program s.pc S).length ∧ y.state.halted = false ∧ WellFormed y.state ∧
    Guest.Clean f y.state.mem ∧ y.state.mem 51 = s.mem 51 ∧ y.state.mem 52 = s.mem 52 ∧
    (∀ j, 258 ≤ j → j < buf → y.state.mem j = s.mem j) ∧
    y.state.time ≤ s.time + price f p s.pc S.length w m n k (svpBits Q).length T ∧
    y.state.peak ≤ s.peak + 2*(y.state.time-s.time) ∧
    (∀ j, 240 ≤ j → j < 256 → y.state.mem j = s.mem j)

theorem execute (start : Start f p out d x q a buf w k X Q s)
    (full : LinearIndependent ℚ Q.col) (clear : Cleared Q X e)
    (here : Guest.Placed H s.pc (program s.pc S))
    (bounded : EveryExecution S (svpBits Q) (T+1) T T (fun _ => True)) :
    ∃ ν, Complete H S f p x q a buf w k T s X Q e start.call.pos ν := by
  unfold program at here
  have ah := start.lay.zHigh
  have bh := start.lay.outHigh
  have heap := start.heap
  rw [Nat.add_mul,← Nat.add_assoc] at heap
  obtain ⟨ν,run⟩ := BatchCharge.execute start.call (by omega : 258 ≤ a+n*n) heap
    start.rounds start.left start.ptr (Compile.placed_left here) bounded
  have after := Compile.placed_right here
  let endPc := s.pc+(Dyn.program s.pc S).length
  let post (r : Exit (Tape n)) (t : State) (_ : Adaptive.Charge) :=
    Selected x q a buf w Q X e start.call.pos r t
  have finish (r) (hr : r ∈ ν.support) : ∃ t charge,
      Adaptive.Move H (edits a buf n k) (cap f endPc w m n k (svpBits Q).length)
        r.state t charge ∧ post r t charge := by
    have atPC := (run.valid r hr).1
    have site : Guest.Placed H r.state.pc (code r.state.pc) := by rw [atPC]; exact after
    rw [show endPc = r.state.pc from atPC.symm]
    exact select run start.toInputs hr full clear start.call.pos site
  obtain ⟨ρ,seg,law,valid⟩ := Flow.postprocess run.physical id post finish
  rw [PMF.map_id,run.law] at law
  refine ⟨ρ,seg,law,?_⟩
  intro y hy
  obtain ⟨r,hr,charge,mv,res,_,value⟩ := valid y hy
  have peak := LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed H _ s y.state start.call.well
    (seg.physical y hy)
  obtain ⟨atPC,ready,_,_,_,_,prior,time,_⟩ := run.valid r hr
  have low := start.bufLow
  have lim : a + (n+k)*n ≤ f := start.lay.zEnd
  have scores : buf + (n+k) ≤ f := start.lay.outEnd
  rw [Nat.add_mul,← Nat.add_assoc] at lim
  have keep (j : ℕ) (hj : (j=51 ∨ j=52 ∨ 240 ≤ j ∧ j < 256) ∨ (258 ≤ j ∧ j < buf) ∨ f ≤ j) :
      y.state.mem j = r.state.mem j := by
    apply mv.frame
    rw [edits,Finset.mem_union,ShortestRAM.mem_writes]
    simp only [touched,Finset.mem_insert,Finset.mem_singleton]
    omega
  refine ⟨by rw [value]; exact res.result,?_,res.alive,mv.well ready.well,?_,
    (keep 51 (by omega)).trans (frame run hr (by unfold Kept; decide)),
    (keep 52 (by omega)).trans (frame run hr (by unfold Kept; decide)),
    fun j lo hi => (keep j (by omega)).trans (prior j lo (by omega)),?_,peak,
    fun j lo hi => (keep j (by omega)).trans (frame run hr (by unfold Kept; omega))⟩
  · rw [res.next,atPC,Dyn.length,length]; omega
  · exact fun j hj => (keep j (by omega)).trans (ready.clean j hj)
  · have pay := mv.bound.2
    unfold endPc at pay
    rw [Dyn.length] at pay
    rw [mv.path.time]
    exact (Nat.add_le_add time pay).trans_eq (Nat.add_assoc ..)

theorem observed (h : Complete H S f p x q a buf w k T s X Q e pos μ) :
    μ.map (fun y => read n y.state.mem) = SVPBoost.output S Q T k pos Greedy.tie := by
  rw [SVPBoost.output,← h.law,PMF.map_comp]
  exact Repeat.map_on fun y hy => (h.valid y hy).1.read

theorem error (h : Complete H S f p x q a buf w k T s X Q e pos μ)
    (full : LinearIndependent ℚ Q.col) (sol : SVPBoost.Trial S Q T) :
    μ.toOuterMeasure {y | ¬ Shortest Q (read n y.state.mem)} ≤ ((1:ℝ≥0∞)/3)^k := by
  have miss := SVPBoost.output_error pos full sol k Greedy.tie
  rw [← observed h, PMF.toOuterMeasure_map_apply] at miss
  exact miss

#print axioms program
#print axioms execute
#print axioms observed
#print axioms error
end CVPRelease.BatchPick
