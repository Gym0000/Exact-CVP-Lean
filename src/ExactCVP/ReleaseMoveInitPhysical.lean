import ExactCVP.ReleaseMoveInitDraw

/-!
# One joint law from the raw entry to the optional request

The plan's duration can depend on the tape. The segment resumes each exit
with its own unused fuel and the actual final state of the full caller.
-/

namespace CVPRelease.MoveInit

open LinftySVP.Algorithm (Memory Program State run run_add WellFormed space)
open LinftySVP.Algorithm.Structured
open RSA.RAM.Lib.Compose (frame_union_trans)
open CVPRelease.Flow (Exit Segment)
open TapeRAM (tapeOut)

variable {P : Program} {s z t : State} {d p n H k : ℕ} {A : Spec.Basis d n}
  {x : NetTape.Tape n H} {y : Exit (NetTape.Tape n H)} {μ : PMF (Exit (NetTape.Tape n H))}

/-- The two actual breakpoints of a particular return, first after setup
and then after the tape writer. -/
def Realized (P : Program) (s : State) (p : ℕ) (A : Spec.Basis d n) {H : ℕ}
    (y : Exit (NetTape.Tape n H)) : Prop :=
  ∃ z k, Site P s z p n H ∧ Tail P z y.state p A y.value k ∧ y.ticks = frontTicks n H + k

structure DrawRun (P : Program) (s : State) (p : ℕ) (A : Spec.Basis d n) (H : ℕ)
    (μ : PMF (Exit (NetTape.Tape n H))) : Prop where
  segment : Segment P s (totalTicks n H) μ
  fair : μ.map Exit.value = Draw.fairBits (NetTape.length n H)
  paths : ∀ y ∈ μ.support, Realized P s p A y

theorem totalTicks_eq (n H : ℕ) : totalTicks n H = frontTicks n H + MovePlan.ticks n H := by
  rw [totalTicks, MoveDraw.ticks, frontTicks, Nat.add_assoc]

theorem Site.complete (g : Site P s z p n H) (A : Spec.Basis d n) :
    ∃ μ, DrawRun P s p A H μ := by
  choose ret bill h using g.tail A
  let finish (a : NetTape.Tape n H) : Exit (NetTape.Tape n H) :=
    ⟨a,ret a,frontTicks n H + bill a⟩
  refine ⟨(Draw.fairBits (NetTape.length n H)).map finish, ⟨?_,?_,?_⟩, ?_, ?_⟩
  · intro y hy
    obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    rw [totalTicks_eq]
    exact Nat.add_le_add_left (h a).steps _
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    change ret a ∈ (run P (frontTicks n H + bill a) s).support
    rw [run_add, g.law, PMF.bind_map]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨a,ha,by
      rw [Function.comp_apply,(h a).span.run,PMF.mem_support_pure_iff]⟩
  · intro N hn
    rw [totalTicks_eq] at hn
    conv_lhs => rw [← Nat.add_sub_of_le (show frontTicks n H ≤ N by omega),
      run_add,g.law,PMF.bind_map]
    rw [PMF.bind_map]
    apply Flow.bind_on
    intro a _
    have := (h a).steps
    change run P (N-frontTicks n H) (tapeOut z a) =
      run P (N-(frontTicks n H+bill a)) (ret a)
    conv_lhs => rw [show N-frontTicks n H = bill a + (N-(frontTicks n H+bill a)) by omega,
      run_add,(h a).span.run,PMF.pure_bind]
  · rw [PMF.map_comp]
    exact PMF.map_id _
  · intro y hy
    obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact ⟨z,bill a,g,h a,rfl⟩

/-- Arbitrary memory away from the three input cells, arbitrary time and peak,
arbitrary code outside the indicated image. No assumption on the basis. -/
theorem physical (A : Spec.Basis d n) (hp : 258 ≤ p) (e : Entry s.mem p n H)
    (live : s.halted = false) (atCode : At P s.pc (code s.pc)) :
    ∃ μ, DrawRun P s p A H μ := by
  obtain ⟨_,g⟩ := connected hp e live atCode
  exact g.complete A

/-- The stable descriptors are distinct from the writer arguments 200 and 201,
which the plan may reuse. -/
structure Saved (p n H : ℕ) (m : Memory) : Prop extends Entry m p n H where
  res : m 225 = (r p n H : ℤ)
  matrix : m 226 = (q p n H : ℤ)
  frontier : m 228 = (next p n H : ℤ)

theorem Site.saved (g : Site P s z p n H) (x : NetTape.Tape n H) :
    Saved p n H (tapeOut z x).mem := by
  have e := MoveDraw.retained (layout g.init.high) g.init.result.toStart g.gen x
  have fr := g.gen.call.frame (TapeRAM.tapeLaw_mem x)
  have high := g.init.high
  refine ⟨⟨e.rank,e.height,e.base⟩,e.out,e.mat,(fr 228 ?_).trans g.init.result.frontier⟩
  simp only [TapeRAM.tapeWrites, TapeRAM.descriptors, TapeRAM.writerRegs, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton, RSA.RAM.Lib.Compose.mem_rg]
  omega

theorem Saved.keep {m u : Memory} (e : Saved p n H m) (hp : 258 ≤ p)
    (fr : SameOutside (planWrites (r p n H) (q p n H) n) m u) : Saved p n H u := by
  have hold (a : ℕ) (low : 210 ≤ a ∧ a ≤ 212 ∨ a = 225 ∨ a = 226 ∨ a = 228) : u a = m a := by
    apply fr
    rw [mem_planWrites]
    unfold q r
    omega
  exact ⟨⟨(hold 210 (by decide)).trans e.rank,(hold 211 (by decide)).trans e.height,
    (hold 212 (by decide)).trans e.base⟩,(hold 225 (by decide)).trans e.res,
    (hold 226 (by decide)).trans e.matrix,(hold 228 (by decide)).trans e.frontier⟩

theorem keep_tape {m u : Memory} (hp : 258 ≤ p) (old : TapeRAM.Resident m p x)
    (fr : SameOutside (planWrites (r p n H) (q p n H) n) m u) : TapeRAM.Resident u p x := by
  intro i
  refine (fr _ ?_).trans (old i)
  rw [mem_planWrites]
  unfold q r
  have := i.isLt
  omega

theorem protected_cells {m u : Memory} (hp : 258 ≤ p) (fr : SameOutside (totalWrites p n H) m u) :
    (∀ a, 100 ≤ a → a < 200 → u a = m a) ∧
    (∀ a, 257 ≤ a → (a < p ∨ next p n H ≤ a) → u a = m a) := by
  constructor <;> intro a lo hi <;> apply fr <;> rw [mem_totalWrites] <;> omega

namespace Realized

variable (h : Realized P s p A y)
include h

theorem result :
    y.state.pc = s.pc+336 ∧ y.state.halted = false ∧
    MovePlan.Output A (q p n H) y.state.mem (NetTape.prepare A H y.value) ∧
    (y.state.mem 227 = 1 ↔ ∃ c, NetTape.prepare A H y.value = .ask c) ∧
    (y.state.mem 227 = 0 ↔ (NetTape.prepare A H y.value).query? = none) := by
  obtain ⟨z,k,g,f,_⟩ := h
  have pc : z.pc = s.pc+25 := g.init.pc
  exact ⟨by rw [f.pc,pc], f.live, f.output, MovePlan.flag A _ _ f.output⟩

theorem stored : Saved p n H y.state.mem ∧ TapeRAM.Resident y.state.mem p y.value := by
  obtain ⟨z,k,g,f,_⟩ := h
  exact ⟨(g.saved y.value).keep g.init.high f.exactRun.frame,
    keep_tape g.init.high (g.gen.resident y.value) f.exactRun.frame⟩

theorem frame : SameOutside (totalWrites p n H) s.mem y.state.mem := by
  obtain ⟨z,k,g,f,_⟩ := h
  have seen : tapeOut z y.value ∈ (run P (frontTicks n H) s).support := by
    rw [frontTicks, g.init.resume]
    exact g.gen.call.physical (TapeRAM.tapeLaw_mem _)
  exact frame_union_trans (g.front_prefix.frame _ le_rfl _ seen) f.exactRun.frame

theorem preserved :
    (∀ a, 100 ≤ a → a < 200 → y.state.mem a = s.mem a) ∧
    (∀ a, 257 ≤ a → (a < p ∨ next p n H ≤ a) → y.state.mem a = s.mem a) :=
  protected_cells (by obtain ⟨_,_,g,_⟩ := h; exact g.init.high) h.frame

theorem time : y.state.time ≤ s.time + totalCost p n H s.pc := by
  obtain ⟨_,_,g,f,_⟩ := h
  exact g.return_time f

end Realized

namespace DrawRun

variable (g : DrawRun P s p A H μ)
include g

theorem polynomial (hy : y ∈ μ.support) :
    let T := timePoly p.size n.size H.size s.pc.size n H
    y.ticks ≤ 7*H.size + 19 + drawTickPoly n H ∧
    y.state.time ≤ s.time + T ∧ y.state.peak ≤ TapeRAM.baseline s + 2*T ∧
    space y.state.mem ≤ TapeRAM.baseline s + 2*T := by
  intro T
  have cost : y.state.time ≤ s.time + T :=
    (g.paths y hy).time.trans (Nat.add_le_add_left (totalCost_le ..) _)
  have growth := TapeRAM.run_growth (g.segment.physical y hy)
  have base : TapeRAM.baseline y.state ≤ TapeRAM.baseline s + 2*T := by omega
  exact ⟨(g.segment.bounded y hy).trans (totalTicks_le ..), cost,
    (le_max_left ..).trans base, (le_max_right ..).trans base⟩

theorem well (wf : WellFormed s) (hy : y ∈ μ.support) :
    WellFormed y.state ∧ y.state.peak ≤ s.peak + 2*(y.state.time - s.time) :=
  ⟨Verdict.run_wellFormed _ _ wf (g.segment.physical y hy),
    LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed _ _ _ _ wf (g.segment.physical y hy)⟩

end DrawRun

#print axioms physical
#print axioms Realized.stored
#print axioms Realized.preserved
#print axioms DrawRun.polynomial
#print axioms DrawRun.well
end CVPRelease.MoveInit
