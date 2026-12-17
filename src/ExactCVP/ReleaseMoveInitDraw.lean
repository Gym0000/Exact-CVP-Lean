import ExactCVP.ReleaseMoveInitCost
import ExactCVP.ReleaseMoveInitFrame

/-! # Physical tape generation and deterministic processing in one caller -/

namespace CVPRelease.MoveInit

open LinftySVP.Algorithm (Program State run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TapeRAM (tapeTicks tapeOut tapeWrites tapeText)

variable {P : Program} {s z t : State} {d p n H k : ℕ} {A : Spec.Basis d n}
  {x : NetTape.Tape n H}

/-- Exact observation point just after writing the last tape cell. -/
def frontTicks (n H : ℕ) := ticks H + tapeTicks (NetTape.length n H)

def frontWrites (p n H : ℕ) := writes ∪ tapeWrites p (NetTape.length n H)

def totalWrites (p n H : ℕ) :=
  frontWrites p n H ∪ planWrites (r p n H) (q p n H) n

theorem mem_frontWrites {a : ℕ} : a ∈ frontWrites p n H ↔
    20 ≤ a ∧ a ≤ 23 ∨ a = 200 ∨ a = 201 ∨ a = 206 ∨ a = 208 ∨ a = 225 ∨
    a = 226 ∨ a = 228 ∨ a = 256 ∨ p ≤ a ∧ a < r p n H := by
  simp only [frontWrites, Finset.mem_union, mem_writes, tapeWrites, TapeRAM.descriptors,
    TapeRAM.writerRegs, Finset.mem_insert, Finset.mem_singleton, mem_rg, r]
  omega

/-- The three contiguous high regions have no gaps or uncharged trailing cell. -/
theorem mem_totalWrites {a : ℕ} : a ∈ totalWrites p n H ↔
    20 ≤ a ∧ a < 54 ∨ 200 ≤ a ∧ a ≤ 206 ∨ a = 208 ∨ 213 ≤ a ∧ a ≤ 215 ∨
    220 ≤ a ∧ a ≤ 228 ∨ a = 256 ∨ p ≤ a ∧ a < next p n H := by
  rw [totalWrites, Finset.mem_union, mem_frontWrites, mem_planWrites]
  unfold next q r
  omega

/-- Both parts of the unchanged draw are placed relative to the reached state. -/
structure Site (P : Program) (s z : State) (p n H : ℕ) : Prop where
  init : Execution P s z p n H
  draw : At P z.pc (MoveDraw.code z.pc)
  gen : TapeRAM.TapeRun (window p n H) P z p (NetTape.length n H)
  plan : At P (z.pc+15) (MovePlan.program (z.pc+15))

theorem connected (hp : 258 ≤ p) (e : Entry s.mem p n H) (live : s.halted = false)
    (atCode : At P s.pc (code s.pc)) : ∃ z, Site P s z p n H := by
  obtain ⟨z,g,_,ok,l,start,here⟩ := handoff hp e live atCode
  refine ⟨z,g,here,?_,?_⟩
  · unfold MoveDraw.code at here
    exact TapeRAM.tape_run hp l.front.fit start.tape ok here.left
  · unfold MoveDraw.code at here
    have last := here.right
    rw [TapeRAM.image, LinftySVP.Algorithm.Structured.fragment_length, TapeRAM.tape_size] at last
    exact last

/-- The witness includes the exact count on this particular tape. -/
structure Tail (P : Program) (z t : State) (p : ℕ) (A : Spec.Basis d n) {H : ℕ}
    (x : NetTape.Tape n H) (k : ℕ) : Prop where
  steps : k ≤ MovePlan.ticks n H
  pc : t.pc = z.pc+311
  live : t.halted = false
  output : MovePlan.Output A (q p n H) t.mem (NetTape.prepare A H x)
  exactRun : Edge.ExactRun (window p n H) MovePlan.text (tapeOut z x).mem t.mem k
    (planWrites (r p n H) (q p n H) n)
  span : Span (window p n H) (z.pc+311) P (tapeOut z x) t k

namespace Site

variable (g : Site P s z p n H)
include g

theorem law : run P (frontTicks n H) s =
    (Draw.fairBits (NetTape.length n H)).map (tapeOut z) := by
  rw [frontTicks, g.init.resume, g.gen.call.law, TapeRAM.tapeLaw_fair]

theorem tape_marginal :
    (run P (frontTicks n H) s).map (Draw.observe p (NetTape.length n H)) =
      Draw.fairBits (NetTape.length n H) := by
  rw [frontTicks, g.init.resume, g.gen.marginal, TapeRAM.tapeLaw_fair]

theorem front_prefix : WritePrefix P s (frontTicks n H) (frontWrites p n H) :=
  writePrefix_append g.init.toPlaced.returned
    (writePrefix_mono g.init.toPlaced.trace.writes Finset.subset_union_left)
    (writePrefix_mono g.gen.call.writes Finset.subset_union_right)

/-- The writer's state function is independent of the host suffix. Price the
very same state in a copy ending at its fall-through PC. -/
theorem writer_time (x : NetTape.Tape n H) :
    (tapeOut z x).time ≤ z.time + (window p n H).unit (z.pc+15) *
      tapeTicks (NetTape.length n H) := by
  let B : Program := List.replicate z.pc .halt ++ TapeRAM.image tapeText z.pc
  have here : At B z.pc (TapeRAM.image tapeText z.pc) := by
    intro i _
    simp [B, List.getElem?_append_right]
  have len : B.length = z.pc+15 := by
    rw [show B = _ ++ _ from rfl, List.length_append, List.length_replicate, TapeRAM.image,
      LinftySVP.Algorithm.Structured.fragment_length, TapeRAM.tape_size]
  have same := TapeRAM.tape_run g.init.high (layout g.init.high).front.fit
    g.init.result.tape g.init.live here
  exact len ▸ same.call.time x

theorem plan_site (x : NetTape.Tape n H) :
    At P (tapeOut z x).pc (MovePlan.program (tapeOut z x).pc) := by
  rw [g.gen.call.pc]
  exact g.plan

theorem tail (A : Spec.Basis d n) (x : NetTape.Tape n H) :
    ∃ t k, Tail P z t p A x k := by
  have lay := layout (n := n) (H := H) g.init.high
  have e := MoveDraw.retained lay g.init.result.toStart g.gen x
  obtain ⟨u,k,steps,rate,out,fr,pre⟩ := plan_runs A lay e
  obtain ⟨t,mem,pc,live,paid⟩ := steps (tapeOut z x) rfl
  have lim : (tapeOut z x).pc + (lowered MovePlan.text).size = z.pc+311 := by
    rw [g.gen.call.pc,MovePlan.size]
  refine ⟨t,k,rate,pc.trans lim,live (g.gen.call.live x),mem.symm ▸ out,?_,
    paid P (g.gen.call.live x) (g.plan_site x) _ lim.le⟩
  rw [mem]
  exact ⟨steps,fr,pre⟩

theorem plan_prefix (h : Tail P z t p A x k) :
    WritePrefix P (tapeOut z x) k (planWrites (r p n H) (q p n H) n) :=
  h.exactRun.writes P _ rfl (g.gen.call.live x) (g.plan_site x)

theorem return_time (h : Tail P z t p A x k) : t.time ≤ s.time + totalCost p n H s.pc := by
  have first := g.init.time
  have write := g.writer_time x
  have final := h.span.time
  have pc : z.pc = s.pc+25 := g.init.pc
  have tick := Nat.mul_le_mul_left ((window p n H).unit (z.pc+311)) h.steps
  have pay := Nat.mul_le_mul_right (tapeTicks (NetTape.length n H))
    (unit_mono (window p n H) (show z.pc+15 ≤ z.pc+311 by omega))
  rw [totalCost, MoveDraw.ticks, Nat.mul_add, show s.pc+336 = z.pc+311 by omega]
  omega

end Site

#print axioms connected
#print axioms Site.law
#print axioms Site.tape_marginal
#print axioms Site.tail
#print axioms Site.return_time
end CVPRelease.MoveInit
