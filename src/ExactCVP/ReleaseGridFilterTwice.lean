import ExactCVP.ReleaseGridFilterDual

/-! # Two independent timelines on a single host trajectory -/

namespace CVPRelease.GridFilter

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run run_add instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized)
open Spec (Basis)
open LevelReuse (Cache)
open Grid (Width)
open GridRAM (pack PairAt pairValue)
open ExpLoop (Exact)
open CVPBase (gsLengthSq)

variable {m n a p b d k j r : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {q : Width} {qs : List Width} {u v : Memory}
  {C : Cache n} {W : Window} {s z : State} {P : Program}

variable {e L : ℕ}

/-- The adapter runs from the first return state. Both visits and
all resulting instruction charges refer to this one host program. -/
structure TwoPasses (a : ℕ) (C : Cache n) (A : Basis m n) (p b d e : ℕ)
    (qs : List Width) (P : Program) (s mid next z : State) (L : ℕ) : Prop where
  first : Placed a C A p b d qs P s mid L
  bridge : run P 4 mid = PMF.pure next
  restart : run P (fuel A d qs + 4) s = PMF.pure next
  site : next.pc = s.pc+162
  second : Placed a C A p (dest A b d qs) e qs P next z L

structure DualPlaced (a : ℕ) (C : Cache n) (A : Basis m n) (p b d e : ℕ)
    (qs : List Width) (P : Program) (s z : State) (L : ℕ) : Prop where
  execution : Metered (dualWindow a b d e C qs) dual
    (dualWrites b (accepted A d qs).length (accepted A e qs).length)
    P s z (dualSteps A d e qs) L
  passes : ∃ mid next, TwoPasses a C A p b d e qs P s mid next z L
  result : DualResult a C A p b d e qs z.mem
  time : z.time ≤ s.time + dualFee a b d e n L (fields C qs) qs.length

theorem two_passes (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (l : Layout a p b n qs.length) (pos : Positive qs)
    (input : Input a (cache D X y) p b d qs s.mem) (hot : s.mem 121 = (e : ℤ))
    (live : s.halted = false) (here : At P s.pc (dualProgram s.pc)) (lim : s.pc+320 ≤ L)
    (runZ : run P (dualSteps A d e qs) s = PMF.pure z) :
    ∃ mid next, TwoPasses a (cache D X y) A p b d e qs P s mid next z L := by
  have loc : At P s.pc (fragment ctl (lowered dual) s.pc) := here
  obtain ⟨mid, go⟩ := placed rep full hn l pos input live
  have first := go P loc.first L (by omega)
  have hot' := (first.execution.frame 121 (free_port l.high (by decide))).trans hot
  obtain ⟨r₁,r₂,_⟩ := dual_room l (cache D X y) d e A
  have depth := r₂.depth
  obtain ⟨u, step, ⟨args, _⟩, _, _⟩ := switch_exact l r₁.capacity
    (show e ≤ (dualWindow a b d e (cache D X y) qs).hi by omega) first.result hot'
  obtain ⟨next, mem, pc, alive, bridge⟩ := step mid rfl
  subst u
  obtain ⟨_, midPC, awake⟩ := first.returned
  have atMid : At P mid.pc (fragment ctl (lowered (block switchOps)) mid.pc) := by
    rw [midPC]
    exact loc.second.first
  have shift := (bridge P awake atMid _ le_rfl).run
  have rel : run P (fuel A d qs + 4) s = PMF.pure next :=
    (first.execution.resume 4).trans shift
  have nextPC : next.pc = s.pc+162 := by rw [pc,midPC]; rfl
  have atNext : At P next.pc (program next.pc) := by rw [nextPC]; exact loc.second.second
  obtain ⟨last, advance⟩ := placed rep full hn (l.grow (dest_le A b d qs).1) pos args (alive awake)
  have second := advance P atNext L (by omega)
  have eq : last = z := by
    rw [dualSteps, ← Nat.add_assoc, run_add, rel, PMF.pure_bind, second.execution.span.run] at runZ
    exact ExpLoop.same_state runZ
  subst last
  exact ⟨mid, next, first, shift, rel, nextPC, second⟩

theorem dual_placed (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (l : Layout a p b n qs.length) (pos : Positive qs)
    (input : Input a (cache D X y) p b d qs s.mem) (hot : s.mem 121 = (e : ℤ))
    (live : s.halted = false) :
    ∃ z, ∀ P, At P s.pc (dualProgram s.pc) → ∀ L, s.pc+320 ≤ L →
      DualPlaced a (cache D X y) A p b d e qs P s z L := by
  have size := (dual_room l (cache D X y) d e A).2.2
  obtain ⟨z, result, go⟩ := metered dual_checked size
    (dual_exact rep full hn l pos input hot) live
  refine ⟨z, fun P code L lim => ?_⟩
  have exec := go P code L lim
  exact ⟨exec, two_passes rep full hn l pos input hot live code lim exec.span.run, result,
    dual_cost l exec⟩

theorem DualPlaced.preserved (h : DualPlaced a C A p b d e qs P s z L)
    (hj : j ≤ dualSteps A d e qs) {v : State} (hv : v ∈ (run P j s).support) (r : ℕ)
    (hr : r = 105 ∨ (220 ≤ r ∧ r ≤ 255) ∨ (257 ≤ r ∧ r < b) ∨
      dest A (dest A b d qs) e qs ≤ r) : v.mem r = s.mem r := by
  obtain ⟨_,_,pass⟩ := h.passes
  have hb := pass.first.layout.high
  have high := pass.second.layout.high
  have := (dest_le A b d qs).1
  have := (dest_le A (dest A b d qs) e qs).1
  apply h.execution.stores.frame j hj v hv r
  unfold dest at *
  rw [dualWrites, Finset.mem_union, Finset.mem_union]
  rintro (hit|hit|hit)
  · exact away hb (by omega) hit
  · simp [switchWrites] at hit
    omega
  · exact away high (by omega) hit

#print axioms two_passes
#print axioms dual_placed
#print axioms DualPlaced.preserved

end CVPRelease.GridFilter
