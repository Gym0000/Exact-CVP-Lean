import ExactCVP.ReleaseOriginalCastSpace

/-!
# Relabel the supported exits of the placed original forest

The state, running time, program, remaining fuel and physical next PC are
unchanged. Both branches pay the real switch price at the relocated PC.
-/
namespace CVPRelease.OriginalCast

open LinftySVP.Algorithm (Program State Memory space run)
open Spec (Basis)
open SpineLaw (Rows rank)
open PickScan (Fraction)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)

variable {m n d a f g ch G b : ℕ} {B : Basis m n} {t : Fin m → ℚ} {q : ℚ}
    {C : Rows (rank B q)} {s : State} {P : Program} {p : Fraction} {hd : 15*d ≤ n}

/-- This is only a change of value type on the same physical segment. -/
theorem relabel {α β : Type} {v : PMF α} {post : α → State → Prop}
    {next : β → State → Prop} {μ : PMF (Exit α)}
    (h : Stage P s b v post μ) (k : α → β)
    (link : ∀ x u, post x u → next (k x) u) :
    Stage P s b (v.map k) next
      (μ.map (fun x => Exit.mk (k x.value) x.state x.ticks)) := by
  refine ⟨h.segment.map k, ?_, ?_⟩
  · rw [← h.law, PMF.map_comp, PMF.map_comp]
    rfl
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact ⟨link _ _ (h.post x hx).1, (h.post x hx).2⟩

/-- An observation at the exit costs no additional instructions. -/
theorem observe {v : PMF (Rows n)} {post : Rows n → State → Prop}
    {μ : PMF (Exit (Rows n))} (h : Stage P s b v post μ)
    (read : ∀ xs u, post xs u → AppendRoots.readback n u.mem = xs) :
    μ.map (fun y => AppendRoots.readback n y.state.mem) = v :=
  Eq.trans (CVPRelease.Repeat.map_on fun y hy => read _ _ (h.post y hy).1) h.law

/-- Both counters are charged even for an incoming state with a stale peak. -/
theorem resources {α : Type} {v : PMF α} {post : α → State → Prop}
    {μ : PMF (Exit α)} (h : Stage P s b v post μ) (y : Exit α) (hy : y ∈ μ.support) :
    y.ticks ≤ b ∧ y.state ∈ (run P y.ticks s).support ∧ y.state.time ≤ s.time+b ∧
    y.state.peak ≤ max s.peak (space s.mem) + 2*b ∧
    space y.state.mem ≤ max s.peak (space s.mem) + 2*b := by
  have reached := h.segment.physical y hy
  have time := (h.post y hy).2
  have growth := TapeRAM.run_growth reached
  have bound : TapeRAM.baseline y.state ≤ TapeRAM.baseline s + 2*b := by omega
  exact ⟨h.segment.bounded y hy,reached,time,(le_max_left ..).trans bound,
    (le_max_right ..).trans bound⟩

def prefixPrice (h : Room hd B q a f G C p) (t : Fin m → ℚ) (g ch pc : ℕ) :=
  LayerTables.prefixFee (args B q d a f) p (columns (widen hd) B t) (rhs B t)
    (Twice.inputDen B t) g ch (cut (widen hd) B q) G (child (widen hd) B q C) h pc

noncomputable def charge (h : Room hd B q a f G C p) (t : Fin m → ℚ)
    (g ch L pc : ℕ) :=
  prefixPrice h t g ch pc +
    ForestSwitch.price (request h) (basis (widen hd) B) t q (child (widen hd) B q C)
      true (LayerTables.ports (args B q d a f) p G (child (widen hd) B q C).length m
        (cut (widen hd) B q) h) L (pc+760)

/-- Direct interface to the real feed and context. Even here the caller
supplies only the original-rank cache. The ratio can be unreduced. -/
theorem placed (h : Room hd B q a f G C p) (entry : Entry hd B t q a f g ch C p s)
    (addr : s.mem 184 = (G:ℤ))
    (cells : CacheRAM.Materialized G (LevelReuse.prepare B t) s.mem)
    (full : LinearIndependent ℚ B.col) (pos : 0 < q) (val : (p.num:ℚ)/p.den = q)
    (site : Guest.Placed P s.pc (LayerTables.original s.pc)) :
    ∃ μ, Stage P s (charge h t g ch P.length s.pc) (law hd B t q a C)
        (Output hd B t q a f C s) μ ∧
      μ.map (fun y => AppendRoots.readback n y.state.mem) = law hd B t q a C := by
  let e := widen hd
  obtain ⟨ν,st,_⟩ := LayerTables.build (x := args B q d a f) (A := basis e B)
    (child := child e B q C) (t := t) (Q := q)
    h entry addr (materialized e cells) (represents e B t) (full_cast e full)
    (canonical e B t) pos val (index_eq e B q) site
  have original := relabel st (roots e) (next := Output hd B t q a f C s)
    (fun _ _ result => finish (h := h) result)
  exact ⟨_,original,observe original fun _ _ out => out.read⟩

noncomputable def price (hd : 15*d ≤ n) (h : Input B t q d a f g ch G C s) (P : Program) :=
  charge (h.context hd) t g ch P.length s.pc

/-- Original-rank machine interface. All cut, index, dimension and scale
equalities needed at the widened type have been discharged. -/
theorem execute (hn : 0 < n) (hd : 15*d ≤ n) (full : LinearIndependent ℚ B.col)
    (h : Input B t q d a f g ch G C s)
    (site : Guest.Placed P s.pc (LayerTables.original s.pc)) :
    ∃ μ, Stage P s (price hd h P) (law hd B t q a C) (Output hd B t q a f C s) μ ∧
      μ.map (fun y => AppendRoots.readback n y.state.mem) = law hd B t q a C :=
  placed (h.context hd) (h.feed hn hd) h.addr h.cells full h.positive h.value site

#print axioms LayerTables.original
#print axioms prefixPrice
#print axioms charge
#print axioms relabel
#print axioms resources
#print axioms placed
#print axioms execute
end CVPRelease.OriginalCast
