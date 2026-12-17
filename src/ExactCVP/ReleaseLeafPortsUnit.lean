import ExactCVP.ReleaseLeafPortsPacked
import ExactCVP.ReleaseLeafPortsPlaced

/-! # Exact arithmetic boundary executions on resident cumulative arrays -/

namespace CVPRelease.LeafPorts

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open EndLeaf (Request)

open LinftySVP.Algorithm (init)
open EndLeaf.Boundary (host host_at)

namespace Boundary

/-- For the positive release series even a singleton has mass greater
than one. Test the zero-iteration case on an actual unit table below. -/
theorem series_mass {d r D c : ℕ} {q : Request d r D c} (hq : 0 < q.Q) :
    1 < mass q := by
  let x := q.base.leaf
  have lo : 2^(ScalarBounds.bits x.xs.length + x.p + 3) ≤ mass q :=
    (IntegerTable.total_bounds _ _ _ _ (q.base.variance_pos hq)).1
  exact lt_of_lt_of_le (one_lt_pow₀ (by decide) (by omega)) lo

/-- The generic machine takes a single final cumulative word, with all
unread memory left arbitrary. -/
def exampleParams (cut stride k : ℕ) : Params := ⟨⟨258,259,262,280,284,300⟩,1,3,cut,3,stride,k⟩

private theorem one_cell {T : ℕ} (pos : 0 < T) (cut stride k pc clock peak : ℕ)
    (tail : Program) (old : Memory) :
    let x := exampleParams cut stride k
    let P := host pc text tail
    ∃ m z, x.Regs m ∧ m 258 = (T : ℤ) ∧ (∀ j ∈ writes, m j = old j) ∧
      let s := {init m with pc := pc, time := clock, peak := peak}
      x.Execution T (x.radius T pc) P s z := by
  intro x P
  obtain ⟨m,regs,fr⟩ := register_input x (old.update 258 T)
  have atCell : m 258 = (T : ℤ) := by rw [fr 258 (by decide)]; simp
  have b : x.Fit := by constructor <;> simp [x,exampleParams]
  let tab : Suffix.Table 1 := Suffix.store (fun _ => T)
  have eq : Suffix.total tab = T := by
    rw [Suffix.total_eq_sum]
    simp [tab,Suffix.lookup_store]
  have cells : PickRow.Cumulative tab x.a.sums m := by
    apply (PickRow.cumulative_iff tab).mpr
    intro i
    have all : Weights.cumulative (Suffix.lookup tab) i = T := by
      rw [← eq, Suffix.total,Weights.Pure.total_eq,← Lookup.total_eq _ (by decide)]
      exact congrArg _ (Subsingleton.elim i _)
    rw [all,show i.val = 0 by have : i.val < 1 := i.isLt; omega]
    exact atCell
  let s := {init m with pc := pc, time := clock, peak := peak}
  obtain ⟨z,e⟩ := Params.placed (s := s) b (show 0 < 1 by decide) (eq.symm ▸ pos : 0 < Suffix.total tab)
    regs cells le_rfl rfl (host_at pc text tail)
  change x.Execution (Suffix.total tab) (x.radius (Suffix.total tab) pc) P s z at e
  rw [eq] at e
  refine ⟨m,z,regs,atCell,?_,e⟩
  intro j hj
  rw [mem_writes] at hj
  rw [fr j, Finsupp.update_apply,ite_eq_right (show j ≠ 258 by omega)]
  simp only [registers,Finset.mem_union,Finset.mem_singleton,mem_rg]
  omega

/-- There are no halving iterations. The entire reverse reservation
and the destination advance still have to be computed and charged. -/
theorem total_one (stride k pc clock peak : ℕ) (tail : Program) (old : Memory) :
    let x := exampleParams 1 stride k
    let P := host pc text tail
    ∃ m z, x.Regs m ∧ m 258 = 1 ∧ (∀ j ∈ writes, m j = old j) ∧
      let s := {init m with pc := pc, time := clock, peak := peak}
      x.Execution 1 (x.radius 1 pc) P s z ∧ run P 29 s = PMF.pure z ∧
      Ticket.Executed P writes s 29 [(258,1)] ∧ z.mem 21 = 0 ∧ z.mem 20 = 0 ∧
      z.mem 253 = 300 ∧ TapeRAM.Args z.mem 300 stride ∧
      z.mem 250 = ((300+stride : ℕ) : ℤ) ∧ z.mem 219 = ((300+stride+3 : ℕ) : ℤ) := by
  intro x P
  obtain ⟨m,z,regs,cell,dirty,e⟩ := one_cell (T := 1) (by decide) 1 stride k pc clock peak tail old
  have n : x.length 1 = stride := by
    simp [x,exampleParams,Params.length,Params.front,Params.back,show Nat.clog 2 1 = 0 by decide]
  have tick : ticks 1 = 29 := by decide
  have path := e.paid.returned
  have obs := e.observed
  rw [tick] at path obs
  have o : x.Output 1 z.mem := e.out
  have tape := o.tape
  have vec := o.vec
  have dest := o.dest
  rw [n] at tape
  rw [Params.vec,n] at vec
  rw [Params.dst,Params.vec,n] at dest
  refine ⟨m,z,regs,cell,dirty,e,path,obs,?_,?_,?_,tape,vec,dest⟩
  · rw [o.clog]; decide
  · rw [o.front]; rfl
  · rw [o.reverse]; rfl

/-- A power of two and its successor differ by a complete attempt
block. The 29 attempts exercise the cube of the original rank. -/
theorem power_edge (k : ℕ) (old : Memory) :
    (∃ m z, run (host 37 text []) 50 {init m with pc := 37, peak := 0} = PMF.pure z ∧
      m 258 = 8 ∧ z.mem 21 = 3 ∧ z.mem 201 = 104 ∧ z.mem 219 = 407) ∧
    (∃ m z, run (host 37 text []) 57 {init m with pc := 37, peak := 0} = PMF.pure z ∧
      m 258 = 9 ∧ z.mem 21 = 4 ∧ z.mem 201 = 133 ∧ z.mem 219 = 436) := by
  constructor
  · obtain ⟨m,z,_,cell,_,e⟩ := one_cell (T := 8) (by decide) 1 17 k 37 0 0 [] old
    have path := e.paid.returned
    rw [show ticks 8 = 50 by decide] at path
    exact ⟨m,z,path,cell,e.out.clog,e.out.tape.len,e.out.dest⟩
  · obtain ⟨m,z,_,cell,_,e⟩ := one_cell (T := 9) (by decide) 1 17 k 37 0 0 [] old
    have path := e.paid.returned
    rw [show ticks 9 = 57 by decide] at path
    exact ⟨m,z,path,cell,e.out.clog,e.out.tape.len,e.out.dest⟩

#print axioms series_mass
#print axioms total_one
#print axioms power_edge

end Boundary

end CVPRelease.LeafPorts
