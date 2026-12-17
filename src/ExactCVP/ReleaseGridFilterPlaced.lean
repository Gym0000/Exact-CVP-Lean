import ExactCVP.ReleaseGridFilterTimeline

/-! # Arbitrary live placement and prefix preservation -/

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

variable {L : ℕ}

/-- A single return state accounts for the real host trace, pricing,
the contiguous output and all search visits in the original order. -/
structure Placed (a : ℕ) (C : Cache n) (A : Basis m n) (p b d : ℕ)
    (qs : List Width) (P : Program) (s z : State) (L : ℕ) : Prop where
  layout : Layout a p b n qs.length
  input : Input a C p b d qs s.mem
  execution : Metered (window a b d C qs) text (writes b (accepted A d qs).length)
    P s z (fuel A d qs) L
  result : Result a C A p b d qs z.mem
  timeline : Timeline a C A p b d qs P s
  time : z.time ≤ s.time + fee a b d n L (fields C qs) qs.length

theorem placed (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (l : Layout a p b n qs.length) (pos : Positive qs)
    (input : Input a (cache D X y) p b d qs s.mem) (live : s.halted = false) :
    ∃ z, ∀ P, At P s.pc (program s.pc) → ∀ L, s.pc+158 ≤ L →
      Placed a (cache D X y) A p b d qs P s z L := by
  have room := tight l (cache D X y) d
  have size : (lowered text).size ≤ (window a b d (cache D X y) qs).hi :=
    (show (lowered text).size ≤ 256 by rw [text_size]; decide).trans room.top.le
  obtain ⟨z, result, go⟩ := metered checked size (exact_run rep full hn room pos input) live
  refine ⟨z, fun P code L lim => ?_⟩
  have e := go P code L lim
  refine ⟨l, input, e, result, ?_, e.cost l⟩
  rintro xs q ys rfl
  exact visit_at rep full hn l pos input live code

namespace Placed

variable (h : Placed a C A p b d qs P s z L)
include h

theorem runs : Runs (window a b d C qs) text s.mem (ticks n qs.length)
    (writes b (accepted A d qs).length) (Result a C A p b d qs) :=
  ⟨z.mem, _, h.execution.path, fuel_le .., h.result, h.execution.frame, h.execution.pre⟩

theorem returned : run P (fuel A d qs) s = PMF.pure z ∧ z.pc = s.pc+158 ∧ z.halted = false :=
  ⟨h.execution.span.run, h.execution.pc, h.execution.live⟩

theorem preserved (hj : j ≤ fuel A d qs) {v : State} (hv : v ∈ (run P j s).support) :
    SameOutside (writes b (accepted A d qs).length) s.mem v.mem ∧
    Source a C p qs v.mem ∧ Ports p qs.length d v.mem ∧
    v.mem 105 = s.mem 105 ∧ (∀ r, 220 ≤ r → r ≤ 255 → v.mem r = s.mem r) ∧
    (∀ r, 257 ≤ r → r < b → v.mem r = s.mem r) ∧
    (∀ r, dest A b d qs ≤ r → v.mem r = s.mem r) := by
  have fr := h.execution.stores.frame j hj v hv
  have hb := h.layout.high
  exact ⟨fr, h.input.src.frame h.layout fr, h.input.ports.frame hb fr,
    fr _ (away hb (by omega)), fun i lo hi => fr i (away hb (by omega)),
    fun i lo hi => fr i (away hb (by omega)), fun i hi => fr i (away hb (by
      unfold dest at hi
      omega))⟩

theorem inside (hj : j < fuel A d qs) {v : State} (hv : v ∈ (run P j s).support) :
    v.halted = false ∧ s.pc ≤ v.pc ∧ v.pc < s.pc+158 := by
  obtain ⟨on, lo, hi, _⟩ := h.execution.localBounds j hj v hv
  exact ⟨on,lo,hi⟩

end Placed

#print axioms placed
#print axioms Placed.runs
#print axioms Placed.preserved

end CVPRelease.GridFilter
