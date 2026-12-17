import ExactCVP.ReleaseListHeadersCost

/-! # The physical load between ticks 22 and 23 -/
namespace CVPRelease.ListHeaders

open LinftySVP.Algorithm (Memory State Program run run_one run_add instructionCost
  deterministicState step_deterministic addressBits bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open WarmClear (scaleAt)
open Spec (Basis)
open TapeRAM (Tape)
open HotSetup (Ready finish)
open CVPBase.Distance (denominator)

variable {m n p f b : ℕ} {B : Basis m n} {t : Fin m → ℚ} {w : Tape n} {side : Side}
  {a : Args} {d : View} {c : Call} {P : Program} {x z u y : State}

/-- This check is against the installed image, including the load opcode. -/
theorem load_site (side : Side) (pc : ℕ) :
    (code side.variant pc)[22]? = some (.load 163 23) ∧
    (code side.variant pc)[23]? = some (.add 185 163 20) := by
  cases side <;> exact ⟨rfl, rfl⟩

theorem breakpoint (input : Input side.variant m n a d u.mem) (live : u.halted = false)
    (site : Guest.Placed P u.pc (code side.variant u.pc)) :
    ∃ v, run P 22 u = PMF.pure v ∧ v.pc = u.pc+22 ∧ v.halted = false ∧
      Located m n a v.mem ∧ Warm m n a d v.mem := by
  have loc : At P u.pc (TapeRAM.image (.seq (block (copyOps side.variant))
      (.seq (block pointerOps) (block loadOps))) u.pc) := by cases side <;> exact site
  obtain ⟨_, first, mid⟩ := copy_exact d input.ports input.high
  have size : (lowered (block (copyOps side.variant))).size = 15 := by cases side <;> rfl
  obtain ⟨j, left⟩ := CacheRAM.charge first mid size live (P := P) loc.first
  have next : At P j.pc (TapeRAM.image (block pointerOps) j.pc) := by
    rw [left.pc]
    exact loc.second.first
  have saved := input.source.keep left.frame
  have warm : Warm m n a d j.mem := by cases side <;> exact saved
  obtain ⟨_, second, result⟩ := pointer_exact left.result warm
  obtain ⟨v, right⟩ := CacheRAM.charge second result (len := 7) rfl left.live (P := P) next
  have lo := warm.low
  have keep : v.mem (scaleAt a.base m n) = j.mem (scaleAt a.base m n) := by
    apply right.frame
    simp only [pointerWrites, Finset.mem_insert, Finset.mem_singleton, scaleAt, WarmClear.gramBase,
      WarmClear.scoreBase]
    omega
  refine ⟨v, ?_, by rw [right.next, left.next], right.live, right.result,
    lo, warm.room, keep.trans warm.scale, warm.layout⟩
  rw [show 22 = 15+7 from rfl, run_add, left.deterministic, PMF.pure_bind, right.deterministic]

/-- The exact cost of the single load counts both encoded register indices,
the computed address and the magnitude of the selected scale. -/
theorem load_cost (v : State) (atWord : v.mem 23 = (p : ℤ)) (payload : v.mem p = (b : ℤ)) :
    instructionCost v.mem (.load 163 23) = 14 + p.size + b.size := by
  simp only [instructionCost, FasterSVP.RAM.Instr.cost, atWord, Int.toNat_natCast, payload]
  rfl

structure LoadTrace (P : Program) (u y : State) (p D : ℕ) : Prop where
  trace : ∃ v j : State, run P 22 u = PMF.pure v ∧ v.pc = u.pc+22 ∧ v.halted = false ∧
    P[v.pc]? = some (.load 163 23) ∧ v.mem 23 = (p : ℤ) ∧ v.mem p = (D : ℤ) ∧
    run P 1 v = PMF.pure j ∧ j.mem 163 = v.mem p ∧
    j.time = v.time + (14 + p.size + D.size) ∧
    P[j.pc]? = some (.add 185 163 20) ∧ run P 1 j = PMF.pure y

theorem load_trace (input : Input side.variant m n a d u.mem) (live : u.halted = false)
    (site : Guest.Placed P u.pc (code side.variant u.pc))
    (out : Placed side.variant m n a d P u y) : LoadTrace P u y (scaleAt a.base m n) d.D := by
  obtain ⟨v, head, pc, running, addr, data⟩ := breakpoint input live site
  have fetch : P[v.pc]? = some (.load 163 23) := by
    rw [pc, site 22 (by rw [length, side.duration]; decide), (load_site side u.pc).1]
  let j := deterministicState v (.load 163 23)
  have step : run P 1 v = PMF.pure j := by
    rw [run_one]
    exact step_deterministic P v _ running fetch (by simp) (by simp)
  have jpc : j.pc = u.pc + 23 := congrArg (· + 1) pc
  have cost : j.time = v.time + instructionCost v.mem (.load 163 23) := rfl
  rw [load_cost v addr.address data.scale] at cost
  have copy : P[j.pc]? = some (.add 185 163 20) := by
    rw [jpc, site 23 (by rw [length, side.duration]; decide), (load_site side u.pc).2]
  have tail := out.deterministic
  rw [side.duration, show 24 = (22+1)+1 from rfl, run_add, run_add, head, PMF.pure_bind,
    step, PMF.pure_bind] at tail
  refine ⟨v, j, head, pc, running, fetch, addr.address, data.scale, step, ?_, cost, copy, tail⟩
  change (v.mem.update 163 (v.mem (v.mem 23).toNat)) 163 = _
  simp [addr.address]

theorem warm_trace (r : Ready true x p f b B t w z) (hp : p ≤ f)
    (old : Retained (finish f m n) z.mem u.mem) (desc : Descriptors side z.mem u.mem)
    (call : Scalars c u.mem) (live : u.halted = false)
    (site : Guest.Placed P u.pc (code side.variant u.pc)) :
    ∃ y, WarmExit side p f b c B t w P u y ∧
      LoadTrace P u y (scaleAt (side.base f m n) m n) (denominator B (side.query B t w)) := by
  obtain ⟨y, out⟩ := warm r hp old desc call live site
  exact ⟨y, out, load_trace (warm_input r hp old desc call).1 live site out.certified⟩

#print axioms load_site
#print axioms breakpoint
#print axioms load_cost
#print axioms load_trace
#print axioms warm_trace
end CVPRelease.ListHeaders
