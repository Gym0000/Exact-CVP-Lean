import ExactCVP.ReleaseCutGramPrefix

/-!
# Physical return, price and frame in an arbitrary host

The cost uses the larger of the data endpoint and the relocated return
PC. The data window can be selected from shape, addresses and input
magnitude alone. Neither that window nor the cut occurs in the code.
-/

namespace CVPRelease.CutGram

open LinftySVP.Algorithm (Memory State Program run run_add WellFormed addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Layered.Main
open RSA.RAM.Lib (PrefixIn rg)
open RSA.RAM.Lib.Compose (Runs mem_rg)
open GramCore (Column Data)
open GramRAM

variable {W : Window} {x y : Memory} {s z : State} {P : Program}
  {p q m n w k : ℕ} {A : Data m n} {t : Column m}

/-- The source and the dimension are preserved even in the middle of a batch. -/
theorem source_preserved (lay : GramLayout W p q m n)
    (input : FullInput p q A t x) (fr : SameOutside (writes p m n) x y) :
    y 210 = (m : ℤ) ∧ Packed y q A t := by
  have hp := lay.pLow
  have hq := lay.qLow
  refine ⟨(fr _ (by rw [mem_writes]; omega)).trans input.dim, ?_⟩
  intro j hj r
  have src : q+j*m+r.val ∈ rg q ((n+1)*m) := Edge.row_mem q (⟨j, by omega⟩ : Fin (n+1)) r
  have away := Finset.disjoint_left.mp lay.sep src
  rw [mem_rg] at away
  exact (fr _ (by rw [mem_writes]; omega)).trans (input.xs j hj r)

/-- One deterministic, live return. All intermediate statements concern
the given host P, the original entry state s and the same return z. -/
structure Execution (W : Window) (P : Program) (s z : State) (p q w : ℕ)
    (A : Data m n) (t : Column m) (k : ℕ) : Prop where
  placed : Placed W P s z cutText (ticks m n k) (writes p m n) (Computed p q w A t k)
  law : run P (ticks m n k) s = PMF.pure z
  pc : z.pc = s.pc+86
  live : z.halted = false
  bounds : PrefixBounds P s (ticks m n k) W.hi (W.env (s.pc+86)).width
  time : z.time ≤ s.time + W.unit (s.pc+86) * ticks m n k
  peak : WellFormed s → z.peak ≤ s.peak + 2 * (W.unit (s.pc+86) * ticks m n k)
  frames : ∀ j ≤ ticks m n k, ∀ v ∈ (run P j s).support,
    v.halted = false ∧ SameOutside (writes p m n) s.mem v.mem ∧
    v.mem 210 = (m : ℤ) ∧ Packed v.mem q A t
  cuts : ∀ i ≤ k, ∃ y, run P (headTicks m n i) s = PMF.pure y ∧
    y.pc = s.pc+13 ∧ y.halted = false ∧ Head p q A t k i y.mem ∧
    run P (loopTicks m (n-k) (k-i)) y = PMF.pure z
  resume : ∀ fuel, run P (ticks m n k + fuel) s = run P fuel z

/-- The composable and placed certificates share a single exact path. -/
theorem program (lay : GramLayout W p q m n) (input : CutInput p q A t k s.mem)
    (hk : k ≤ n) (ind : LinearIndependent ℚ (GramCore.basis A).col) (small : Small w A t)
    (wide : 3*GramActual.field m n w ≤ W.width) (live : s.halted = false)
    (here : At P s.pc (cutProgram s.pc)) :
    Runs W cutText s.mem (ticks m n k) (writes p m n) (Computed p q w A t k) ∧
    PrefixIn cutText s.mem (ticks m n k) (writes p m n) ∧
    ∃ z, Execution W P s z p q w A t k := by
  obtain ⟨_, path, post⟩ := cut_exact lay input hk ind small wide
  obtain ⟨z, h⟩ := place path post live here
  have cover : s.pc + (lowered cutText).size ≤ s.pc+86 := le_rfl
  refine ⟨path.runs post, path.writes, z, h, h.run_eq, h.pc, h.live, (h.span _ cover).prefix,
    h.time_bound cover, h.peak_bound cover, ?_, fun _ hi =>
      split_at lay input hk ind small wide live here hi h.run_eq, ?_⟩
  · intro j hj v hv
    have fr := h.frame_at hj hv
    exact ⟨h.live_at hj hv, fr, source_preserved lay input.toFullInput fr⟩
  · intro fuel
    rw [run_add, h.run_eq, PMF.pure_bind]

/-- Explicit interface to the table, with the physical frame and cost. -/
theorem cut_placed (lay : GramLayout W p q m n) (input : CutInput p q A t k s.mem)
    (hk : k ≤ n) (ind : LinearIndependent ℚ (GramCore.basis A).col) (small : Small w A t)
    (wide : 3*GramActual.field m n w ≤ W.width) (live : s.halted = false)
    (here : At P s.pc (cutProgram s.pc)) :
    ∃ z, Placed W P s z cutText (ticks m n k) (writes p m n) (Computed p q w A t k) ∧
      run P (ticks m n k) s = PMF.pure z ∧ z.pc = s.pc+86 ∧ z.halted = false ∧
      SameOutside (writes p m n) s.mem z.mem ∧
      z.time ≤ s.time + charge W.hi (s.pc+86) W.width * ticks m n k ∧
      (WellFormed s → z.peak ≤ s.peak + 2*(W.unit (s.pc+86)*ticks m n k)) ∧
      Snapshot p q A t (GramCore.run A t k) k z.mem ∧
      z.mem 214 = (GramCore.run A t k).denom ∧
      Edge.TableAt z.mem p (GramCore.run A t k).cols ∧
      Edge.RowAt z.mem (p+n*m) (GramCore.run A t k).target ∧
      z.mem 216 = ((n-k : ℕ) : ℤ) ∧ z.mem 217 = 0 ∧ Packed z.mem q A t := by
  obtain ⟨z, h⟩ := (program lay input hk ind small wide live here).2.2
  have out := h.placed.result.final
  exact ⟨z, h.placed, h.law, h.pc, h.live, h.placed.frame, h.time, h.peak, out,
    out.denom, out.ys.col, out.ys.target, out.count, h.placed.result.exhausted, out.xs⟩

def high (p q m n : ℕ) := max n (max (p+(n+1)*m) (q+(n+1)*m))

def window (p q m n w : ℕ) : Window :=
  ⟨258, high p q m n, 3*GramActual.field m n w, by decide⟩

theorem layout (w : ℕ) (hp : 257 < p) (hq : 257 < q)
    (sep : Disjoint (rg q ((n+1)*m)) (rg p ((n+1)*m))) :
    GramLayout (window p q m n w) p q m n :=
  ⟨hp, hq, (le_max_left ..).trans (le_max_right ..),
    (le_max_right ..).trans (le_max_right ..), le_max_left .., sep⟩

/-- No width or workspace premise beyond the two disjoint packed regions.
The price uses the actual return address even for a high relocation. -/
theorem physical (hp : 257 < p) (hq : 257 < q)
    (sep : Disjoint (rg q ((n+1)*m)) (rg p ((n+1)*m)))
    (input : CutInput p q A t k s.mem) (hk : k ≤ n)
    (ind : LinearIndependent ℚ (GramCore.basis A).col) (small : Small w A t)
    (live : s.halted = false) (here : At P s.pc (cutProgram s.pc)) :
    let W := window p q m n w
    let a := addressBits (max (high p q m n) (s.pc+86))
    Runs W cutText s.mem (ticks m n k) (writes p m n) (Computed p q w A t k) ∧
    PrefixIn cutText s.mem (ticks m n k) (writes p m n) ∧
    ∃ z, Execution W P s z p q w A t k ∧
      PrefixBounds P s (ticks m n k) (high p q m n) (3*GramActual.field m n w+a+2) ∧
      z.time ≤ s.time + (1 + 3*a + (3*GramActual.field m n w+a+3)^2) * ticks m n k := by
  intro W a
  obtain ⟨cert, pre, z, h⟩ := program (layout w hp hq sep) input hk ind small le_rfl live here
  exact ⟨cert, pre, z, h, h.bounds, h.time⟩

#print axioms source_preserved
#print axioms program
#print axioms cut_placed
#print axioms window
#print axioms physical
end CVPRelease.CutGram
