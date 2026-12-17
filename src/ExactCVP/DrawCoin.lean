import ExactCVP.Base
import ExactCVP.DrawTrace
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds

/-- Split a real write prefix at a random return with a fixed duration. -/
theorem drawWritePrefix_map {A : Type} {μ : PMF A} {f : A → State}
    {P : Program} {s : State} {i k : ℕ} {E : Finset ℕ}
    (law : run P i s = μ.map f) (first : WritePrefix P s i E)
    (next : ∀ a, WritePrefix P (f a) k E) : WritePrefix P s (i+k) E := by
  intro j hj u hu live op fetch addr hit
  by_cases early : j < i
  · exact first j early u hu live op fetch addr hit
  · rw [show j = i+(j-i) by omega, run_add, law, PMF.bind_map] at hu
    obtain ⟨a, _, ha⟩ := (PMF.mem_support_bind_iff ..).mp hu
    exact next a (j-i) (by omega) u ha live op fetch addr hit

/-- The two possible post-states of the single physical randBit at body entry. -/
noncomputable def drawBit (s : State) (b : Bool) : State :=
  s.advance (instructionCost s.mem (.randBit 23)) (s.pc+1)
    (s.mem.update 23 (if b then 1 else 0)) false

/-- One fair opcode followed by two certified continuations. The source for the
    combined trace is exactly uniform on one more bit. -/
theorem DrawRun.fair {w : Window} {P : Program} {s : State} {k L : ℕ} {E : Finset ℕ}
    {g : Bool → (Fin L → Bool) → State}
    (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (.atom (.fairBit 23)) s.pc))
    (reg : 23 < w.hi) (written : 23 ∈ E)
    (next : ∀ b, DrawRun w P (drawBit s b) k E (g b)) :
    DrawRun w P s (1+k) E (fun t : Fin (L+1) → Bool => g (t 0) (Fin.tail t)) := by
  have law : run P 1 s = coin.map (drawBit s) := run_atom P ctl (.fairBit 23) s live placed
  have safe : safeOp w s.mem (.fairBit 23) := by
    simp [safeOp, Op.instruction, memoryAddresses, operands, reg]
  obtain ⟨bounds, paid⟩ := op_bounds safe P.length
  have fetch : P[s.pc]? = some (.randBit 23) := by
    simpa [fragment, locations, Event.instruction, Op.instruction] using placed 0 (by simp [Stmt.size])
  have bitBounds := Constructors.ResourceRulesReturning.one P s _ _ _ fetch bounds
  have bitWrites : WritePrefix P s 1 E :=
    prefixIn_atom (.fairBit r[23]) (m := s.mem) (E := E) written P s rfl live placed
  refine ⟨?_, bitBounds.append law ?_, drawWritePrefix_map law bitWrites (fun b => (next b).writes),
    ?_⟩
  · rw [run_add, law, PMF.bind_map, drawUniform_cons]
    apply congrArg (PMF.bind coin)
    funext b
    simp only [Function.comp_apply, Fin.cons_zero, Fin.tail_cons]
    exact (next b).law
  · intro u hu
    obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
    exact (next b).bounds
  · intro t
    have first : (drawBit s (t 0)).time ≤ s.time + w.unit P.length :=
      Nat.add_le_add_left (cost_le_price paid) s.time
    have rest := (next (t 0)).time (Fin.tail t)
    rw [Nat.mul_add, Nat.mul_one]
    omega

end Pilot.B
