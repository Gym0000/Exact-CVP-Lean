import ExactCVP.ReleaseMoveInitRuns

/-! # Placement, exact instruction prices and the jump into the draw -/

namespace CVPRelease.MoveInit

open LinftySVP.Algorithm (Memory Program State Instr bits run WellFormed instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {p n H : ℕ} {P : Program} {s z y : State}

/-- Every field concerns the same state of the caller and the exact number of steps. -/
structure Execution (P : Program) (s z : State) (p n H : ℕ) : Prop extends
    Lookup.Placed (initWindow p n H) P s z text (ticks H) (ticks H) writes (Ready p n H) [] where
  high : 258 ≤ p
  entry : Entry s.mem p n H

theorem placed (hp : 258 ≤ p) (e : Entry s.mem p n H) (live : s.halted = false)
    (site : At P s.pc (program s.pc)) : ∃ z, Execution P s z p n H := by
  obtain ⟨_,f,out⟩ := path (W := initWindow p n H) hp le_rfl e
  obtain ⟨z,exec⟩ := Lookup.Placed.of_path f le_rfl out live site
  exact ⟨z,exec,hp,e⟩

/-- Exact placement of the two adjacent images, with no return trampoline. -/
theorem handoff (hp : 258 ≤ p) (e : Entry s.mem p n H) (live : s.halted = false)
    (site : At P s.pc (code s.pc)) :
    ∃ z, Execution P s z p n H ∧ z.pc = s.pc+25 ∧ z.halted = false ∧
      MovePlan.Layout (window p n H) p (r p n H) (q p n H) n H ∧
      MoveDraw.Start z.mem p (r p n H) (q p n H) n H ∧
      At P z.pc (MoveDraw.code z.pc) := by
  unfold code at site
  obtain ⟨z,g⟩ := placed hp e live site.left
  have pc : z.pc = s.pc+25 := g.pc
  refine ⟨z,g,pc,g.live,layout hp,g.result.toStart,?_⟩
  have right := site.right
  rw [program_length] at right
  rw [pc]
  exact right

/-- The operand envelope includes the width of relocated jump targets. -/
def width (p n H pc : ℕ) := (max (next p n H) (pc+25)).size + 2

def cost (p n H pc : ℕ) := (initWindow p n H).unit (pc+25) * ticks H

private theorem direct_bounds {m : Memory} {i : Instr} {cells d : ℕ}
    (ok : GaussRAM.direct i = true) (low : ∀ a ∈ memoryAddresses 0 i, a ≤ 256)
    (bound : InstructionBounds cells d m i) : InstructionBounds 258 d m i := by
  cases i <;> simp [GaussRAM.direct, memoryAddresses, InstructionBounds] at ok low bound ⊢ <;>
    omega

namespace Execution

variable (g : Execution P s z p n H)
include g

theorem resume (extra : ℕ) : run P (ticks H + extra) s = run P extra z := by
  rw [LinftySVP.Algorithm.run_add, g.toPlaced.returned, PMF.pure_bind]

theorem well (wf : WellFormed s) : WellFormed z :=
  Verdict.run_wellFormed P (ticks H) wf (by rw [g.toPlaced.returned]; simp)

theorem time : z.time ≤ s.time + cost p n H s.pc :=
  (g.span (s.pc+25) le_rfl).time

theorem during {j : ℕ} (hj : j ≤ ticks H) (hy : y ∈ (run P j s).support) :
    y.halted = false ∧ Entry y.mem p n H ∧ SameOutside writes s.mem y.mem ∧
    (∀ a, 100 ≤ a → a < 200 → y.mem a = s.mem a) ∧
    (∀ a, 257 ≤ a → y.mem a = s.mem a) := by
  have fr := g.toPlaced.during hj hy
  exact ⟨MatVec.live_prefix g.toPlaced.returned g.live hj hy, g.entry.keep fr, fr,
    fun a _ _ => fr a (by rw [mem_writes]; omega),
    fun a _ => fr a (by rw [mem_writes]; omega)⟩

theorem direct : GaussRAM.DirectPrefix P s (ticks H) (width p n H s.pc) := by
  have all : (program s.pc).all GaussRAM.direct = true := rfl
  have exactRun : Edge.ExactRun (initWindow p n H) text s.mem z.mem (ticks H) writes :=
    ⟨g.path.steps, g.toPlaced.frame, g.toPlaced.prefixIn⟩
  intro j hj y hy
  have live := (g.during hj.le hy).1
  obtain ⟨i,member,fetch⟩ := MatVec.fetch_local exactRun rfl g.start g.atPC j hj y hy
  have ok := List.all_eq_true.mp all i member
  have bound := (g.span (s.pc+25) le_rfl).prefix j hj y hy live i fetch
  refine ⟨live,i,fetch,ok,?_⟩
  have wb := direct_bounds ok (MatVec.direct_low text s.pc i member) bound
  simpa only [width, initWindow, Window.env, Nat.zero_add, LinftySVP.Algorithm.addressBits,
    FasterSVP.RAM.bitsN] using wb

/-- The summands are the machine prices at actual fetches in the arbitrary host. -/
theorem charge :
    (∃ states ops, GaussRAM.PriceTrace P s z (ticks H) states ops ∧
      z.time = s.time + ∑ j ∈ Finset.range (ticks H), instructionCost (states j).mem (ops j)) ∧
    LinftySVP.Algorithm.LinkedBounds.PrefixBounds P s (ticks H) 258 (width p n H s.pc) ∧
    z.time ≤ s.time + cost p n H s.pc := by
  obtain ⟨v,ops,tr⟩ := g.direct.trace g.toPlaced.returned
  exact ⟨⟨v,ops,tr,tr.time⟩, g.direct.bounds, g.time⟩

/-- A read of any word beyond the three inputs has an earlier actual write.
In particular loading an arbitrarily wide initial scratch word is impossible. -/
theorem clean {j : ℕ} (hj : j < ticks H) (hy : y ∈ (run P j s).support)
    {i : Instr} (fetch : P[y.pc]? = some i) {a : ℕ} (read : a ∈ KernelRAM.readCells y.mem i) :
    a = 210 ∨ a = 211 ∨ a = 212 ∨ KernelRAM.WrittenBefore P s j a := by
  by_contra! bad
  let cap := s.time + cost p n H s.pc
  let x : ℤ := ((2^cap : ℕ) : ℤ)
  let s' : State := { s with mem := s.mem.update a x }
  have entry' : Entry s'.mem p n H := by
    constructor
    · simpa [s', Finsupp.update_apply, Ne.symm bad.1] using g.entry.rank
    · simpa [s', Finsupp.update_apply, Ne.symm bad.2.1] using g.entry.height
    · simpa [s', Finsupp.update_apply, Ne.symm bad.2.2.1] using g.entry.base
  obtain ⟨v,alt⟩ := placed (P := P) (s := s') g.high entry' g.start g.atPC
  have big : cap < bits x := by
    change cap < (2^cap : ℕ).size
    exact lt_of_not_ge (fun le => (lt_irrefl _) (Nat.size_le.mp le))
  have start : KernelRAM.Diff a x s s' := ⟨rfl,rfl,rfl⟩
  have exactRun : Edge.ExactRun (initWindow p n H) text s.mem z.mem (ticks H) writes :=
    ⟨g.path.steps,g.toPlaced.frame,g.toPlaced.prefixIn⟩
  exact (KernelRAM.no_read_before_write exactRun g.start g.atPC start alt.toPlaced.returned
    alt.pc (alt.time.trans_lt big) hj hy bad.2.2.2).2 i fetch read

end Execution

#print axioms placed
#print axioms handoff
#print axioms Execution.charge
#print axioms Execution.clean
end CVPRelease.MoveInit
