import ExactCVP.ReleaseLeafPortsBatch

/-! # Charges and preservation along each supported stopped execution -/

namespace CVPRelease.LeafPorts

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open EndLeaf (Request)

open CVPRelease.Flow (Exit)
open LeafBatch (Row area Trace)

variable {d r D c k pc : ℕ} {q : Request d r D c} {a : Bases} {m u : Memory}
    {s z : State} {P : Program}

variable {x : Exit (List (Row (15*d+r)))}

/-- Exact shape of the allowed high footprint, including zero-width
records and a zero count. The batch multiplies only the output region. -/
theorem area_iff {j : ℕ} :
    j ∈ area (job q a k pc) 0 k ↔
      (20 ≤ j ∧ j ≤ 256) ∨
      (a.free ≤ j ∧ j < a.free + q.reader.count + (15*d+r) + k*(15*d+r)) := by
  simp only [area,LeafBatch.Job.ptr_zero,job,bases,dest,Finset.mem_union,mem_rg]
  omega

theorem Arrays.preserve (h : Arrays q a m) (b : Layout q a)
    (f : SameOutside (area (job q a k pc) 0 k) m u) : Arrays q a u := by
  apply h.keep b
  intro j hi lo
  exact f j (by rw [area_iff]; omega)

/-- Store targets, instruction sums and the peak refer to the same path.
The data and frame facts hold before and after every tick on it. -/
theorem Result.accounting (rlt : Result q a k P s x) (b : Layout q a) (h : Input q a k s.mem) :
    let E := area (job q a k s.pc) 0 k
    let T := time q a k s.pc
    SameOutside E s.mem x.state.mem ∧ Arrays q a x.state.mem ∧
    ∃ states ops, Trace P s.pc (s.pc+600) E s x.state x.ticks states ops ∧
      x.state.time = s.time + ∑ i ∈ Finset.range x.ticks, instructionCost (states i).mem (ops i) ∧
      (∑ i ∈ Finset.range x.ticks, instructionCost (states i).mem (ops i)) ≤ T ∧
      x.state.peak = max s.peak ((Finset.range x.ticks).sup fun i => space (states (i+1)).mem) ∧
      ∀ j ≤ x.ticks, states j ∈ (run P j s).support ∧
        SameOutside E s.mem (states j).mem ∧ Arrays q a (states j).mem ∧
        (states j).time ≤ s.time + T ∧ (states j).peak ≤ TapeRAM.baseline s + 2*T ∧
        space (states j).mem ≤ TapeRAM.baseline s + 2*T := by
  obtain ⟨states,ops,tr⟩ := rlt.route.trace
  obtain ⟨total,cap,peak⟩ := tr.fees rlt.clock
  have frame := (tr.during rlt.clock le_rfl).2.1
  rw [tr.finish] at frame
  refine ⟨frame,h.arrays.preserve b frame,states,ops,tr,total,cap,peak,?_⟩
  intro j hj
  obtain ⟨visit,fr,meters⟩ := tr.during rlt.clock hj
  exact ⟨visit,fr,h.arrays.preserve b fr,meters⟩

#print axioms area_iff
#print axioms Arrays.preserve
#print axioms Result.accounting

end CVPRelease.LeafPorts
