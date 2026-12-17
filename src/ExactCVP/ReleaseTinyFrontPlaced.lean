import ExactCVP.ReleaseTinyFrontFrames

/-! # One deterministic, billed invocation in any live caller -/

namespace CVPRelease.TinyFront

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Data Column)
open FlagLayout (Bases Layout Header)
open Edge (ExactRun)
open CVP.Parameters (Schedule)
open CacheRAM (Charged)
open LinftySVP.Algorithm (run_add)
open LinftySVP.Algorithm (WellFormed)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

variable {a : Bases} {c : Schedule} {L m n w : ℕ} {D : ℤ}
  {X : Data m n} {y : Column m} {A : Spec.Basis m n} {t : Fin m → ℚ}
  {P : Program} {s b r z g u v : State}

/-- The same return state witnesses the nested charged calls, the complete
image, the instruction bill, physical stores and all postconditions. -/
structure Execution (P : Program) (s v : State) (a : Bases) (X : Data m n) (y : Column m)
    (D : ℤ) (w : ℕ) (A : Spec.Basis m n) (t : Fin m → ℚ) : Prop
    extends Charged (window a m n w) P s v text 358 (ticks m n) (writes a m n)
      (Output a X y D w A t s.mem) where
  calls : ∃ b r z g u, Calls P s b r z g u v a X y D w A
  stores : CacheRAM.Stores P s (ticks m n) (h a m n) n v.mem
  bill : DenomRAM.Billed P s v (ticks m n)
  before : ∀ j < ticks m n, ∀ x ∈ (run P j s).support, s.pc ≤ x.pc ∧ x.pc < s.pc+358
  frames : ∀ j ≤ ticks m n, ∀ x ∈ (run P j s).support, Frame a X y D w s.mem j x.mem
  operands : PrefixBounds P s (ticks m n) (d a m n) (8*(budget a m n w s.pc)^2)
  time : v.time ≤ s.time + fee a m n w s.pc
  peakBound : WellFormed s → v.peak ≤ s.peak + 2*fee a m n w s.pc

theorem placed (header : Header c L m n D a n s.mem) (lay : Layout L m n a)
    (data : GramRAM.Packed s.mem a.cols X y) (unused : Guest.Clean a.free s.mem)
    (pos : 0 < n) (dim : n ≤ m) (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (small : GramRAM.Small w X y) (den : bits D ≤ w)
    (live : s.halted = false) (here : At P s.pc (program s.pc)) :
    ∃ v, Execution P s v a X y D w A t := by
  obtain ⟨b, r, z, g, u, v, p⟩ := calls header lay data unused pos dim rep full small den live here
  have done := p.charged header lay unused pos rep full den live here
  have bound := (Nat.le_succ _).trans (operand_bound a m n w s.pc)
  refine ⟨v, done, ⟨b, r, z, g, u, p⟩, p.stores lay pos,
    QueryRAM.billed p.path coin_free live here done.deterministic done.live,
    fun _ hj _ hx => Decode.confined p.path.steps live here hj hx,
    fun _ hj _ hx => p.frame_at header lay data unused pos den live here hj hx,
    done.bounds.mono le_rfl bound, ?_, ?_⟩
  · rw [fee_eq]
    exact done.cost
  · rw [fee_eq]
    exact done.peak

namespace Execution

variable (e : Execution P s v a X y D w A t)
include e

theorem resume (fuel : ℕ) : run P (ticks m n + fuel) s = run P fuel v := by
  rw [run_add, e.deterministic, PMF.pure_bind]

theorem time_poly :
    v.time ≤ s.time + 1700 * (2*m+3*n+w+a.free.size+s.pc.size+15)^7 :=
  e.time.trans (Nat.add_le_add_left (fee_poly ..) _)

/-- A certificate that identifies the return memory as well as its postcondition. -/
theorem certified :
    Runs (window a m n w) text s.mem (ticks m n) (writes a m n)
      (fun u => u = v.mem ∧ Output a X y D w A t s.mem u) :=
  e.exactPath.runs ⟨rfl, e.result⟩

/-- The physical handoff to the last call is valid independently of
which branch the check will take. -/
theorem check_entry :
    ∃ u, run P (prepareTicks m n) s = PMF.pure u ∧ u.pc = s.pc+328 ∧ u.halted = false ∧
      At P u.pc (AdjCheck.program u.pc) ∧ Ready a X y D w u.mem ∧
      run P (AdjCheck.ticks n) u = PMF.pure v ∧
      SameOutside AdjCheck.writes u.mem v.mem ∧
      Chunks.Follows P u (AdjCheck.accessLog (h a m n) (GramRebase.cache D X y)) := by
  obtain ⟨_, _, _, _, u, p⟩ := e.calls
  refine ⟨u, p.prepare_law, ?_, p.adapt.live, p.checkAt, p.adapt.result, p.check.deterministic,
    p.check.frame, p.reads⟩
  rw [p.adapt.next, p.cache.next, p.save.next, p.project.next, p.reset.next]

/-- From publication onward, dereferencing 250 and 251 gives the signed
arrays at every intermediate tick, including the check's control writes. -/
theorem pointers {j : ℕ} {x : State} (lo : rowsTicks m n ≤ j) (hi : j ≤ ticks m n)
    (hx : x ∈ (run P j s).support) :
    (x.mem 250).toNat < f a m n ∧ (x.mem 251).toNat < f a m n ∧
    Edge.TableAt x.mem (x.mem 250).toNat (Xrow X) ∧ Edge.RowAt x.mem (x.mem 251).toNat y := by
  have sc := (e.frames j hi x hx).scores lo
  refine ⟨?_, ?_, sc.read⟩
  · rw [sc.rowPtr, Int.toNat_natCast]
    exact e.result.locations.rowBelow
  · rw [sc.targetPtr, Int.toNat_natCast]
    exact e.result.locations.targetBelow

/-- The last transform and any gaps between the arrays remain usable
even while the comparison is in progress. -/
theorem transform (lay : Layout L m n a) {U : Tiny.Change n}
    (old : Edge.TableAt s.mem a.change U) {j : ℕ} {x : State}
    (hj : j ≤ ticks m n) (hx : x ∈ (run P j s).support) : Edge.TableAt x.mem a.change U := by
  have low := lay.changeHigh
  have top := lay.transformation
  intro i k
  have addr := mem_rg.mp (Edge.row_mem a.change i k)
  exact ((e.frames j hj x hx).high _ (by omega) (by omega)).trans (old i k)

end Execution

#print axioms placed
#print axioms Execution.certified
#print axioms Execution.resume
#print axioms Execution.time_poly
#print axioms Execution.check_entry
#print axioms Execution.pointers
#print axioms Execution.transform
end CVPRelease.TinyFront
